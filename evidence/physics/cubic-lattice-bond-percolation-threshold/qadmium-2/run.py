import base64
import itertools
import json
import os
import zlib
from collections import defaultdict
from functools import cache

os.environ["OPENBLAS_NUM_THREADS"] = "1"

import numpy as np

CLAIM = ["211/1000", "63/200"]
P = 0.315
Q = 1 - P
R = 0.5
MARGIN = 1e-6
SAFETY = 1e-5
HEIGHTS = 7
UNIT = 10**6
BATCH = 17

ABSENT, ENTRANCE = -1, 0

ISOLATED, SINK, SOURCE, TOKEN_LOW, TOKEN_HIGH, TOKEN, NEUTRAL = range(7)
LEFT, AHEAD, RIGHT = range(3)
SLOTS = ((0, 1, 2), (2, 3, 4), (4, 5, 6))
SITE_EXITS = (1, 1, 3, 2, 6, 4, 4)
LEGS = (2, 3, 2, 3, 2, 3, 2)
PLAIN, RIGHT_PENDING, AHEAD_PENDING, SIBLING, ELDER = range(5)
USELESS, OPEN_KIND = 5, 6
CLASSES = [(exits, kind) for kind in (PLAIN, SIBLING, ELDER) for exits in (7, 3, 5, 6, 1, 2, 4)]
CLASSES += [(3, RIGHT_PENDING), (1, RIGHT_PENDING), (2, RIGHT_PENDING), (1, AHEAD_PENDING)]
FULL_CLASS = [CLASSES.index(({RIGHT_PENDING: 3, AHEAD_PENDING: 1}.get(kind, 7), kind)) for kind in range(5)]
BEFORE, AFTER, CLOSED = range(3)
APART, SHARED, CUT = range(3)
NEWEST, SPARE = 90, 60

STATES = 20
OPEN = np.array([[slots >> slot & 1 for slot in range(3)] for slots in range(8)], dtype=bool)
FRESH_LAW = np.concatenate([np.zeros(8), np.full(8, R**3), np.zeros(4)])[None]
ABSENT_LAW = np.eye(STATES)[:1]
PASSIVE_LAW = np.concatenate([[1 - R], np.zeros(15), np.full(4, R**3)])
PASSIVE_SLOTS = [2 | side & 1 | (side & 2) << 1 for side in range(4)]
TOP, WAITING, CAPPED = range(3)
AT_CURRENT = 1 << 30
WAITING_SLOTS = (7, 3, 1, 7, 7)


def canonical(labels):
    names = {ENTRANCE: ENTRANCE, ABSENT: ABSENT}
    return tuple(names.setdefault(x, len(names) - 1) for x in labels)


def merge_labels(labels, a, b):
    low, high = min(a, b), max(a, b)
    return tuple(low if x == high else x for x in labels)


def fresh_labels(layer):
    return canonical(tuple(c + 1 if layer >> c & 1 else ABSENT for c in range(4)))


def close_ring(state, layer):
    law = {state: Q ** sum((layer >> c ^ layer >> (c + 1) % 4) & 1 for c in range(4))}
    for c in range(4):
        d = (c + 1) % 4
        if layer >> c & 1 and layer >> d & 1:
            longer = defaultdict(float)
            for labels, weight in law.items():
                longer[labels] += weight * Q
                longer[canonical(merge_labels(labels, labels[4 + c], labels[4 + d]))] += weight * P
            law = longer
    return law


def grow_layer(state, layer, following):
    law = {state[:4]: Q ** bin(layer ^ following).count("1")}
    for c in range(4):
        longer = defaultdict(float)
        for labels, weight in law.items():
            if not following >> c & 1:
                longer[labels + (ABSENT,)] += weight
            elif not layer >> c & 1:
                longer[labels + (20 + c,)] += weight
            else:
                longer[labels + (20 + c,)] += weight * Q
                longer[labels + (state[4 + c],)] += weight * P
        law = longer
    waiting = {x for x in state[4:] if x > 0}
    result = defaultdict(float)
    for labels, weight in law.items():
        if waiting <= set(labels):
            result[canonical(labels)] += weight
    return result


def join_entrance(labels, entrance):
    for c in range(2):
        if entrance >> c & 1 and labels[4 + c] > 0:
            labels = merge_labels(labels, labels[4 + c], ENTRANCE)
    return canonical(labels)


class Transfer:
    def __init__(self):
        self.number = {}
        self.states = []
        self.moves = {}
        self.rings = {}
        self.flooded = [np.zeros(0, dtype=np.int64)] * 4

    def index(self, state):
        if state not in self.number:
            self.number[state] = len(self.states)
            self.states.append(state)
        return self.number[state]

    def move(self, layer, following, source, last=False):
        key = layer, following, source, last
        if key not in self.moves:
            result = defaultdict(float)
            for grown, weight in grow_layer(self.states[source], layer, following).items():
                if last:
                    result[self.index(canonical(grown[4:] + grown[:4]))] += weight
                    continue
                if (following, grown) not in self.rings:
                    self.rings[following, grown] = close_ring(grown, following)
                for target, factor in self.rings[following, grown].items():
                    result[self.index(target)] += weight * factor
            self.moves[key] = np.array(list(result), dtype=np.int32), np.array(list(result.values()))
        return self.moves[key]

    def flood(self, entrance, indices):
        while len(self.flooded[entrance]) <= indices.max():
            known = len(self.flooded[entrance])
            images = [self.index(join_entrance(state, entrance)) for state in self.states[known:]]
            self.flooded[entrance] = np.concatenate([self.flooded[entrance], np.array(images, dtype=np.int64)])
        return self.flooded[entrance][indices]

    def first_layer(self, layer, entrance):
        labels = fresh_labels(layer)
        law = close_ring(labels + labels, layer)
        targets = self.flood(entrance, np.array([self.index(state) for state in law]))
        states, position = np.unique(targets, return_inverse=True)
        return states, np.bincount(position, weights=list(law.values()))[None, :]

    def next_layer(self, states, rows, layer, following, entrance, last=False):
        moves = [self.move(layer, following, state, last) for state in states.tolist()]
        targets = np.concatenate([move[0] for move in moves])
        if len(targets) == 0:
            return targets, np.zeros((len(rows), 0))
        targets = self.flood(entrance, targets)
        weights = np.concatenate([move[1] for move in moves])
        sources = np.repeat(np.arange(len(states)), [len(move[0]) for move in moves])
        reached, position = np.unique(targets, return_inverse=True)
        cells = np.bincount(sources * len(reached) + position, weights=weights, minlength=len(states) * len(reached))
        return reached, rows @ cells.reshape(len(states), len(reached))

    def sweep(self, current, entrances):
        for step, entrance in enumerate(entrances):
            pieces = defaultdict(list)
            for (start, layer), (states, rows) in current.items():
                for following in range(16):
                    if following & entrance == entrance:
                        reached, image = self.next_layer(states, rows, layer, following, entrance)
                        pieces[start, following].append((layer if step else 0, reached, image))
            current = {key: gather(group, 16 if step else 1) for key, group in pieces.items()}
        return current

    def inner_half(self, entrance):
        firsts = [first for first in range(16) if first & entrance[0] == entrance[0]]
        return self.sweep({(first, first): self.first_layer(first, entrance[0]) for first in firsts}, entrance[1:4])

    def outer_half(self, third):
        labels = fresh_labels(third)
        start = {(third, third): (np.array([self.index(labels + labels)]), np.ones((1, 1)))}
        return self.sweep(start, [0] * (HEIGHTS - 4))

    def return_to(self, first, halves):
        group = []
        for (_, layer), (states, rows) in halves.items():
            reached, image = self.next_layer(states, rows, layer, first, 0, last=True)
            group.append((layer, reached, image))
        return gather(group, 16)


def gather(group, width):
    states = np.unique(np.concatenate([reached for _, reached, _ in group]))
    rows = np.zeros((len(group[0][2]), width, len(states)))
    for layer, reached, image in group:
        rows[:, layer, np.searchsorted(states, reached)] = image
    return states, rows.reshape(-1, len(states))


def reach_table(states):
    states = np.array(states)
    table = np.zeros((len(states), 256), dtype=np.uint8)
    for site in range(8):
        same = ((states == states[:, site : site + 1]) & (states != ABSENT)) @ (1 << np.arange(8))
        table[:, 1 << site : 2 << site] = table[:, : 1 << site] | same[:, None].astype(np.uint8)
    return table


def wholly_joined(inner, outer):
    inner_reach, outer_reach = reach_table(inner), reach_table(outer)
    present = sum(1 << site for site in range(8) if inner[0][site] != ABSENT)
    start = ((np.array(inner) == ENTRANCE) @ (1 << np.arange(8))).astype(np.uint8)
    joined = np.repeat(start[:, None], len(outer), axis=1)
    rows, columns = np.arange(len(inner))[:, None], np.arange(len(outer))[None, :]
    while True:
        larger = inner_reach[rows, outer_reach[columns, joined]]
        if np.array_equal(larger, joined):
            return (joined == present).astype(np.float64)
        joined = larger


def by_columns(heights):
    layers = np.arange(16**heights)
    return sum((layers >> 4 * (heights - 1 - h) + c & 1) << heights * (3 - c) + heights - 1 - h for c in range(4) for h in range(heights))


class Block:
    def __init__(self, type_of_mask):
        count, size = type_of_mask.max() + 1, 1 << HEIGHTS
        chance = np.zeros((count, size * size))
        chance[type_of_mask, np.arange(size * size)] = 1
        for site in range(2 * HEIGHTS):
            present = np.arange(size * size)[np.arange(size * size) >> site & 1 == 1]
            chance[:, present] = P * chance[:, present] + Q * chance[:, present ^ 1 << site]
        chance = chance.reshape(count, size, size)
        inner, outer = np.meshgrid(np.arange(4), np.arange(size >> 4), indexing="ij")
        free = (inner >> 1 | (inner & 1) << 1) << 1 | sum((outer >> HEIGHTS - 5 - h & 1) << 4 + h for h in range(HEIGHTS - 4))
        masks = [[(free | first | third << 3).ravel() for third in range(2)] for first in range(2)]
        self.chance = {}
        for bits in np.ndindex(2, 2, 2, 2):
            self.chance[bits] = chance[:, masks[bits[0]][bits[1]][:, None], masks[bits[2]][bits[3]][None, :]]
        self.count, self.free = count, free.size
        self.transfer = Transfer()

    def closings(self, halves, rear_first, rear_third, inner_halves):
        result = {}
        order = np.argsort(by_columns(HEIGHTS - 4))
        for front in np.ndindex(2, 2, 2, 2):
            key = layer_of(front[0], front[2], rear_first), layer_of(front[1], front[3], rear_third)
            present = [half[key][0] for half in inner_halves if key in half]
            if present:
                states = np.unique(np.concatenate(present))
                outer_states, weights = self.transfer.return_to(key[0], halves[key[1]])
                names = self.transfer.states
                outer_names, weights = [names[state] for state in outer_states], weights[order].T
                closing = np.empty((len(states), weights.shape[1]))
                for start in range(0, len(states), 500):
                    inner_names = [names[state] for state in states[start : start + 500]]
                    closing[start : start + 500] = wholly_joined(inner_names, outer_names) @ weights
                result[key] = states, closing
        return result

    def exit_laws(self, entrances):
        count, free, inner_order = self.count, self.free, np.argsort(by_columns(2))
        inner_halves = []
        for entrance in entrances:
            half = self.transfer.inner_half(entrance)
            inner_halves.append({key: (states, rows[inner_order]) for key, (states, rows) in half.items()})
        self.transfer.moves.clear()
        laws = np.zeros((len(entrances), count, count, count))
        outer = free // 4
        for rear_third in np.ndindex(2, 2):
            halves = {}
            self.transfer.moves.clear()
            for front in np.ndindex(2, 2):
                third = layer_of(*front, rear_third)
                halves[third] = self.transfer.outer_half(third)
            for rear_first in np.ndindex(2, 2):
                closings = self.closings(halves, rear_first, rear_third, inner_halves)
                (c2_first, c3_first), (c2_third, c3_third) = rear_first, rear_third
                ahead = self.chance[c3_first, c3_third, c2_first, c2_third].reshape(count, free * free)
                for law, half in zip(laws, inner_halves):
                    sides = np.zeros((free, free * count, count))
                    for c1 in np.ndindex(2, 2):
                        left = np.zeros((free, count, free * free))
                        for c0 in np.ndindex(2, 2):
                            key = layer_of(c0[0], c1[0], rear_first), layer_of(c0[1], c1[1], rear_third)
                            if key not in half:
                                continue
                            states, rows = half[key]
                            known, closing = closings[key]
                            cluster = (rows @ closing[np.searchsorted(known, states)]).reshape((4,) * 4 + (outer,) * 4)
                            cluster = cluster.transpose(3, 7, 0, 4, 1, 5, 2, 6).reshape(free, free, free * free)
                            left += self.chance[c0[0], c0[1], c3_first, c3_third].transpose(2, 0, 1) @ cluster
                        columns = left.reshape(free, count, free, free).transpose(3, 0, 1, 2).reshape(free, free * count, free)
                        sides += columns @ self.chance[c1[0], c1[1], c2_first, c2_third].transpose(2, 1, 0)
                    sides = sides.reshape(free, free, count * count).transpose(1, 0, 2).reshape(free * free, count * count)
                    law += (ahead @ sides).reshape(count, count, count)
        return laws


def layer_of(c0, c1, rear):
    return c0 | c1 << 1 | rear[0] << 2 | rear[1] << 3


def transform(law, change):
    result = defaultdict(float)
    for (sites, blocks), weight in law.items():
        image = change(sites, blocks)
        if image is not None:
            result[image] += weight
    return dict(result)


def fuse(sites, blocks, a, b):
    low, high = min(a, b), max(a, b)
    if (low, high) == (SINK, SOURCE):
        return None
    return tuple(low if x == high else x for x in sites), tuple(low if x == high else x for x in blocks)


def join(law, chance, target):
    result = defaultdict(float)
    for (sites, blocks), weight in law.items():
        result[sites, blocks] += weight * (1 - chance)
        image = fuse(sites, blocks, sites[-1], target(blocks))
        if image is not None:
            result[image] += weight * chance
    return dict(result)


def attach(law, depth):
    return join(law, R, lambda blocks: blocks[depth])


def keep(law, count):
    return transform(law, lambda sites, blocks: (sites, blocks[:count]))


def push(law, label):
    return transform(law, lambda sites, blocks: (sites, blocks + (label,)))


def only_sink(law):
    return transform(law, lambda sites, blocks: (sites, (SINK,)))


def add_site(law, label):
    return transform(law, lambda sites, blocks: (sites + (label,), blocks))


def add_pending(law, corner):
    result = defaultdict(float)
    for (sites, _), weight in law.items():
        for label, part in corner.items():
            result[sites + (label,), ()] += weight * part
    return dict(result)


def simplify(sites, blocks, names, exits):
    reach = defaultdict(int)
    for name, label in zip(names, sites):
        reach[label] |= SITE_EXITS[name] & exits
    numbers = {}

    def rename(label):
        if label < NEUTRAL:
            return label
        if label not in blocks and reach[label] & reach[label] - 1 == 0:
            return ISOLATED
        return numbers.setdefault(label, NEUTRAL + len(numbers))

    return tuple(map(rename, sites)), tuple(map(rename, blocks))


def pending_corners(site, exits, kind, strongest):
    if site == 6 and kind not in (SIBLING, ELDER):
        return []
    chance = R if site == 6 and kind == SIBLING else strongest
    rest = 1 - chance
    if (SITE_EXITS[site] & exits).bit_count() == 1:
        return [{ISOLATED: 1.0}, {ISOLATED: rest, TOKEN: chance}]
    corners = [{ISOLATED: 1.0}, {ISOLATED: rest, TOKEN_LOW: chance}, {ISOLATED: rest, TOKEN_HIGH: chance}]
    corners.append({ISOLATED: rest * rest, TOKEN_LOW: chance * rest, TOKEN_HIGH: rest * chance, TOKEN: chance * chance})
    return corners + [{ISOLATED: 1 - R, first: R * (1 - R), TOKEN: R * R} for first in (TOKEN_LOW, TOKEN_HIGH)]


class Reader:
    def __init__(self, exits, kind, strongest, sites, backward):
        self.exits, self.kind, self.strongest, self.backward = exits, kind, strongest, backward
        self.frontier = {(AFTER if backward else BEFORE, (), APART, 0): {((((), ()), 1.0),): None}}
        for count, site in enumerate(sites, 1):
            self.site, self.names = site, sites[:count]
            self.relevant = SITE_EXITS[site] & exits
            first = site == 4 and not exits & 2
            last = site == 2 and not exits & 2 or site == 4 and not exits & 4
            self.legs = [True] * first + [False] * LEGS[site] + [True] * last
            if backward:
                self.legs.reverse()
            self.spare = (site, kind) in ((2, AHEAD_PENDING), (4, RIGHT_PENDING))
            self.found = defaultdict(dict)
            for (phase, stack, end, self.pending), laws in self.frontier.items():
                for frozen in laws:
                    self.read(phase, stack, end, dict(frozen))
            self.frontier = self.found

    def emit(self, phase, stack, end, law, pending=0):
        law = transform(law, lambda sites, blocks: simplify(sites, blocks, self.names, self.exits))
        self.found[phase, stack, end, self.pending | pending][tuple(sorted(law.items()))] = None

    def read(self, phase, stack, end, law):
        if self.site == 6 and self.kind in (SIBLING, ELDER) and self.relevant:
            self.read_pending(law)
            return
        if self.backward:
            if end != CUT:
                self.emit(CLOSED if phase == BEFORE else phase, (), APART, add_site(keep(law, 0), ISOLATED))
        elif phase == AFTER or SINK not in stack:
            self.emit(phase, (), APART, add_site(keep(law, 0), ISOLATED))
        if not self.relevant:
            return
        if phase == AFTER and not (self.backward and end == CUT):
            self.read_pending(law)
            start = (1, (), False) if end == CUT else (0, stack, end == SHARED)
            self.read_reached(*start, False, add_site(law, SOURCE))
        if end != CUT:
            self.read_fresh(0, phase, stack, end == SHARED, add_site(law, NEWEST))
        elif self.backward:
            self.read_fresh(1, BEFORE, (SINK,), False, attach(only_sink(add_site(law, NEWEST)), 0))

    def read_pending(self, law):
        for corner in pending_corners(self.site, self.exits, self.kind, self.strongest):
            self.emit(AFTER, (), APART, add_pending(law, corner), 1 << self.site)

    def read_reached(self, leg, stack, forced, reached, law):
        if leg == len(self.legs):
            if reached:
                self.emit(AFTER, stack, SHARED, law)
            return
        if not (forced and stack):
            self.read_reached(leg + 1, (), False, reached or not self.legs[leg], keep(law, 0))
        if self.legs[leg]:
            return
        if self.backward and leg == len(self.legs) - 1 and reached:
            self.emit(AFTER, (), CUT, keep(law, 0))
        for depth in range(len(stack)):
            if not forced or depth == len(stack) - 1:
                self.read_reached(leg + 1, stack[: depth + 1], False, reached, keep(law, depth + 1))
        if not forced:
            self.read_reached(leg + 1, stack + (NEUTRAL,), False, reached, push(law, SPARE + leg))

    def read_fresh(self, leg, phase, stack, forced, law, final=False):
        if leg == len(self.legs):
            self.emit(phase, stack, CUT if final else SHARED, law)
            return
        wall = CLOSED if self.backward and phase == BEFORE else phase
        if not (forced and stack) and (self.backward or phase == AFTER or SINK not in stack):
            self.read_fresh(leg + 1, wall, (), False, keep(law, 0))
        if self.legs[leg]:
            if self.spare and phase == AFTER and not (self.backward and leg):
                self.read_fresh(leg + 1, phase, (), False, join(keep(law, 0), self.strongest, lambda blocks: SOURCE))
            return
        for depth in range(len(stack)):
            if not forced or depth == len(stack) - 1:
                joined = attach(keep(law, depth + 1), depth)
                self.read_fresh(leg + 1, phase, stack[: depth + 1], False, joined)
                if stack[depth] == SINK and not self.backward:
                    self.read_fresh(leg + 1, AFTER, (), False, keep(joined, 0), True)
        if forced:
            return
        self.read_fresh(leg + 1, phase, stack + (NEUTRAL,), False, attach(push(law, SPARE + leg), len(stack)))
        if phase == (AFTER if self.backward else BEFORE) and SINK not in stack:
            joined = attach(only_sink(law), 0)
            self.read_fresh(leg + 1, BEFORE, (SINK,), False, joined)
            if not self.backward:
                self.read_fresh(leg + 1, AFTER, (), False, keep(joined, 0), True)

    def halves(self):
        groups = defaultdict(Group)
        for (phase, stack, end, pending), laws in self.frontier.items():
            has_last = (phase == AFTER) != self.backward
            for frozen in laws:
                law = dict(frozen)
                if self.backward and end != CUT or not self.backward and SINK not in stack:
                    self.add(groups[has_last, APART, (), end != APART, pending], law, ())
                if end == CUT:
                    self.add(groups[has_last, CUT, (), True, pending], law, ())
                if end == SHARED:
                    top = len(stack) - 1
                    for lower in itertools.product((False, True), repeat=max(top, 0)):
                        chosen = tuple(depth for depth in range(top + 1) if depth == top or lower[depth])
                        types = tuple(stack[depth] for depth in chosen)
                        if self.backward or (SINK in types) == (SINK in stack):
                            self.add(groups[has_last, SHARED, types, True, pending], law, chosen)
        for group in groups.values():
            group.finish()
        return dict(groups)

    def add(self, group, law, chosen):
        group.add(transform(law, lambda sites, blocks: simplify(sites, tuple(blocks[depth] for depth in chosen), self.names, self.exits)))


class Group:
    def __init__(self):
        self.columns, self.rows = {}, {}

    def add(self, law):
        self.rows[tuple(sorted((self.columns.setdefault(state, len(self.columns)), weight) for state, weight in law.items()))] = None

    def finish(self):
        self.states = list(self.columns)
        self.law = np.zeros((len(self.rows), len(self.states)))
        for number, row in enumerate(self.rows):
            for column, weight in row:
                self.law[number, column] = weight
        del self.columns, self.rows


def compatible(left, right):
    return left[0] != right[0] and left[1:3] == right[1:3] and not (left[1] == APART and left[3] and right[3])


def merge_halves(left, right, exits):
    shift = lambda labels: tuple(label if label < NEUTRAL else label + SPARE for label in labels)
    sites, blocks = left[0] + shift(right[0])[::-1], left[1] + shift(right[1])
    count = len(left[1])
    for depth in range(count):
        if blocks[depth] != blocks[count + depth]:
            image = fuse(sites, blocks, blocks[depth], blocks[count + depth])
            if image is None:
                return None
            sites, blocks = image
    return simplify(sites, (), range(7), exits)[0]


class Surroundings:
    def __init__(self, strongest, window):
        contexts, self.cases = defaultdict(dict), []
        ready, merged = {}, {}
        for exits, kind in CLASSES:
            side = kind if kind in (RIGHT_PENDING, AHEAD_PENDING) or exits & 4 else PLAIN
            if (exits, side) not in ready:
                left = Reader(exits, kind if kind == AHEAD_PENDING else PLAIN, strongest, (0, 1, 2, 3), False).halves()
                right = Reader(exits, side, strongest, (6, 5, 4), True).halves()
                ready[exits, side] = []
                for a, b in itertools.product(left, right):
                    if compatible(a, b):
                        table = merge_table(left[a].states, right[b].states, exits, merged, contexts[exits])
                        ready[exits, side].append((a[4] | b[4], left[a].law, right[b].law.T, table))
            self.cases.append(ready[exits, side])
        self.windows = {exits: window(exits, np.array(list(numbers))) for exits, numbers in contexts.items()}


def merge_table(left, right, exits, merged, contexts):
    table = np.full((len(left), len(right)), -1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            if (exits, a, b) not in merged:
                context = merge_halves(a, b, exits)
                useful = context is not None and SINK in context
                merged[exits, a, b] = contexts.setdefault(context, len(contexts)) if useful else -1
            table[i, j] = merged[exits, a, b]
    return table


def links(contexts):
    marks = np.where((contexts == SINK) | (contexts == SOURCE) | (contexts >= NEUTRAL), 1 << contexts, 0)
    bonds, tokens = np.zeros((len(contexts), 3, 8), dtype=np.int64), np.zeros((len(contexts), 3), dtype=bool)
    for x, slot in itertools.product(range(3), repeat=2):
        site = SLOTS[x][slot]
        bonds[:, x] |= np.where(OPEN[:, slot], marks[:, site][:, None], 0)
        aimed = {LEFT: TOKEN_HIGH, AHEAD: TOKEN, RIGHT: TOKEN_LOW}[slot]
        tokens[:, x] |= (contexts[:, site] == TOKEN) | (contexts[:, site] == aimed)
    return bonds, tokens


def spread(reached, exits):
    exits = exits[0][:, :, None, None], exits[1][:, None, :, None], exits[2][:, None, None, :]
    while True:
        larger = reached
        for marks in exits:
            larger = larger | np.where(larger & marks, marks, 0)
        if np.array_equal(larger, reached):
            return reached
        reached = larger


def failures_after(contexts):
    bonds, tokens = links(contexts)
    source = 1 << SOURCE
    entered = bonds | np.where(tokens, source, 0)[:, :, None]
    older, emitted, plain = (np.zeros((len(contexts), 3, STATES), dtype=np.int64) for _ in range(3))
    older[:, :, 8:16], older[:, :, 16:] = entered, entered[:, :, PASSIVE_SLOTS]
    emitted[:, :, :8] = plain[:, :, 8:16] = bonds & ~source
    shape = len(contexts), STATES, STATES, STATES
    reached = spread(np.full(shape, source), older.transpose(1, 0, 2))
    start = emitted[:, 0][:, :, None, None] | emitted[:, 1][:, None, :, None] | emitted[:, 2][:, None, None, :]
    return (reached | spread(start, plain.transpose(1, 0, 2))) >> SINK & 1 == 0


def failures_through_current(contexts, exits):
    bonds, tokens = links(contexts)
    source = 1 << SOURCE
    entered = bonds | np.where(tokens, source, 0)[:, :, None]
    result = np.zeros((len(contexts), 2))
    for sides in itertools.product((0, 1), repeat=2):
        joined = sides[0], 1, sides[1]
        marks = [(entered[:, x] | joined[x] * AT_CURRENT) * (exits >> x & 1) for x in range(3)]
        for token in range(2):
            reached = spread(np.full((len(contexts), 8, 8, 8), source | token * AT_CURRENT), marks)
            result[:, token] += (reached >> SINK & 1 == 0).mean((1, 2, 3)) / 4
    return result


class Window:
    def __init__(self, exits, contexts):
        batches = [contexts[start : start + 200] for start in range(0, len(contexts), 200)]
        present = [np.arange(STATES if exits >> x & 1 else 1) for x in range(3)]
        failed = [failures_after(batch) for batch in batches]
        fresh = [FRESH_LAW[0] if exits >> x & 1 else ABSENT_LAW[0] for x in range(3)]
        entered = np.concatenate([np.full(8, R**3), np.zeros(12)])
        self.before = np.zeros((len(contexts), 8))
        for chosen in range(8):
            if chosen & ~exits == 0:
                laws = [entered if chosen >> x & 1 else fresh[x] for x in range(3)]
                self.before[:, chosen] = np.concatenate([part @ laws[2] @ laws[1] @ laws[0] for part in failed])
        through = np.concatenate([failures_through_current(batch, exits) for batch in batches])
        self.passed = (1 - R) * self.before[:, :1] + R * through
        failed = np.concatenate([part[:, *np.ix_(*present)].reshape(len(part), -1) for part in failed])
        columns, self.place = np.unique(np.packbits(failed, axis=0), axis=1, return_inverse=True)
        self.failed = np.unpackbits(columns, axis=0, count=len(contexts)).astype(np.float64)


def child_bases(pending, exits):
    bases = []
    for x in range(3):
        left, ahead, right = (pending >> site & 1 for site in SLOTS[x])
        base = USELESS if left else AHEAD_PENDING if ahead else RIGHT_PENDING if right else OPEN_KIND
        bases.append(base if exits >> x & 1 else None)
    return tuple(bases)


def child_kind(x, base, exits, kind, neighbour):
    if base != OPEN_KIND:
        return base
    if x == RIGHT:
        return PLAIN
    if exits >> x + 1 & 1:
        return SIBLING if neighbour else PLAIN
    return ELDER if kind == (AHEAD_PENDING, RIGHT_PENDING)[x] else PLAIN


def slot_law(strengths):
    chances = np.where(OPEN[None], strengths[:, None], 1 - strengths[:, None])
    return chances.prod(2)


class Policy:
    def __init__(self, active, top, waiting, capped):
        self.active, self.top, self.waiting = active, top, waiting
        self.strongest = waiting.max()
        self.rows = {}
        for kind in range(5):
            shortened = waiting[kind].copy()
            shortened[:, LEFT] = capped[kind]
            for version, strengths in enumerate((top[FULL_CLASS[kind]], waiting[kind], shortened)):
                rows = (1 - active[kind])[:, None] * PASSIVE_LAW
                rows[:, :8] += active[kind][:, None] * slot_law(strengths)
                self.rows[kind, version] = rows
        for version in range(3):
            self.rows[USELESS, version] = np.repeat(ABSENT_LAW, len(active[0]), axis=0)

    def before(self, label, number, window):
        exits, kind = CLASSES[number]
        chances = slot_law(self.top[number][label][None])[0]
        token = {AHEAD_PENDING: 1.0, RIGHT_PENDING: self.strongest}.get(kind, 0.0)
        active = self.active[kind][label]
        return active * (window.before @ chances) + (1 - active) * (window.passed @ [1 - token, token])

    def laws_after(self, exit_law, exits):
        for x in range(3):
            if not exits >> x & 1:
                exit_law = exit_law.sum(x, keepdims=True)
        missed = [FRESH_LAW if exits >> x & 1 else ABSENT_LAW for x in range(3)]
        hit = [exit_law.shape[x] > 1 for x in range(3)]

        def rows(x, version, base, kind, neighbour=False):
            return self.rows[child_kind(x, base, exits, kind, neighbour), version]

        @cache
        def right_done(base):
            law = np.zeros((2, *exit_law.shape[:2], STATES))
            law[0] = exit_law[:, :, :1] @ missed[RIGHT]
            if hit[RIGHT]:
                law[1, :1, :1] = exit_law[:1, :1, 1:] @ rows(RIGHT, TOP, base, None)
                if hit[LEFT]:
                    law[1, 1:, :1] = exit_law[1:, :1, 1:] @ rows(RIGHT, WAITING, base, None)
                if hit[AHEAD]:
                    law[1, :, 1:] = exit_law[:, 1:, 1:] @ rows(RIGHT, CAPPED, base, None)
            return law

        @cache
        def ahead_done(base, right_base, kind):
            law, done = np.zeros((2, exit_law.shape[0], STATES, STATES)), right_done(right_base)
            law[0] = missed[AHEAD].T * done.sum(0)[:, :1]
            if hit[AHEAD]:
                for neighbour in range(2):
                    law[1, :1] += rows(AHEAD, TOP, base, kind, neighbour).T @ done[neighbour, :1, 1:]
                    law[1, 1:] += rows(AHEAD, CAPPED, base, kind, neighbour).T @ done[neighbour, 1:, 1:]
            return law.reshape(2, -1, STATES * STATES)

        def law(bases, kind):
            done = ahead_done(bases[AHEAD], bases[RIGHT], kind)
            result = missed[LEFT].T @ done[:, :1].sum(0)
            if hit[LEFT]:
                for neighbour in range(2):
                    result = result + rows(LEFT, TOP, bases[LEFT], kind, neighbour).T @ done[neighbour, 1:]
            return result.reshape(STATES, STATES, STATES)

        return law

    def slack(self, label, exit_law, surroundings):
        smallest = {}
        for exits, window in surroundings.windows.items():
            law = self.laws_after(exit_law, exits)
            present = [np.arange(STATES if exits >> x & 1 else 1) for x in range(3)]
            numbers = [number for number in range(len(CLASSES)) if CLASSES[number][0] == exits]
            asked = {}
            for number in numbers:
                for pending in sorted({case[0] for case in surroundings.cases[number]}):
                    asked[number, pending] = asked.get((number, pending)) or (CLASSES[number][1], child_bases(pending, exits))
            distinct = {key: column for column, key in enumerate(dict.fromkeys(asked.values()))}
            weights = np.zeros((window.failed.shape[1], len(distinct)))
            for (kind, bases), column in distinct.items():
                chances = law(bases, kind)[np.ix_(*present)].ravel()
                weights[:, column] = np.bincount(window.place.ravel(), weights=chances, minlength=len(weights))
            after = window.failed @ weights
            for number in numbers:
                before = self.before(label, number, window)
                for pending, left, right, table in surroundings.cases[number]:
                    difference = np.append(before - after[:, distinct[asked[number, pending]]], 0.0)
                    products = left @ difference[table] @ right
                    smallest[number] = min(smallest.get(number, 1.0), products.min())
        return smallest


def height_images(left, right):
    images = set()
    for turn in range(HEIGHTS):
        for places in ([(turn + h) % HEIGHTS for h in range(HEIGHTS)], [(turn - h) % HEIGHTS for h in range(HEIGHTS)]):
            images.add(tuple(sum((mask >> h & 1) << place for h, place in enumerate(places)) for mask in (left, right)))
    return images


def mirror_types(types):
    images = [height_images(left, right) for left, right in types]
    mirror = []
    for left, right in types:
        matches = [t for t, image in enumerate(images) if (right, left) in image]
        require(len(matches) == 1, "the list of types must contain every mirror image once")
        mirror.append(matches[0])
    return mirror


def classify_masks(types):
    size = 1 << HEIGHTS
    masks, type_of_mask = np.arange(size * size), np.zeros(size * size, dtype=np.int64)
    for t, entrance in enumerate(types):
        for left, right in height_images(*entrance):
            image = left << HEIGHTS | right
            type_of_mask[masks & image == image] = t + 1
    require(type_of_mask[0] == 0 and type_of_mask[1:].min() > 0, "every nonempty mask must contain a type")
    return type_of_mask


def type_laws(types, mirror):
    sources = [t for t in range(len(types)) if t <= mirror[t]]
    entrances = [[left >> h & 1 | (right >> h & 1) << 1 for h in range(HEIGHTS)] for left, right in (types[t] for t in sources)]
    images = np.array([0] + [t + 1 for t in mirror])
    laws = [None] * len(types)
    type_of_mask = classify_masks(types)
    for start in range(0, len(sources), BATCH):
        for t, law in zip(sources[start:], Block(type_of_mask).exit_laws(entrances[start : start + BATCH])):
            require(abs(law.sum() - 1) < 1e-9, "every exit law must have total mass one")
            law = law.transpose(1, 0, 2)[:, :, images]
            laws[t] = law
            if mirror[t] != t:
                laws[mirror[t]] = law.transpose(2, 1, 0)[np.ix_(images, images, images)]
    return laws


def split_into_labels(law, shares):
    count = len(law)
    rest, result = law.copy(), np.zeros((count + len(shares),) * 3)
    mixtures = np.stack([1 - shares, shares], axis=1)
    for size in (3, 2, 1):
        choices = list(itertools.product(range(len(shares)), repeat=size))
        products = np.array([np.prod(np.broadcast_arrays(*np.ix_(*mixtures[list(choice)])), axis=0).ravel() for choice in choices])
        merits = np.array([np.prod([1 - 0.3 * abs(2 * shares[k] - 1) for k in choice]) for choice in choices])
        for axes in itertools.combinations(range(3), size):
            others = [x for x in range(3) if x not in axes]
            view = rest.transpose(*others, *axes)[(..., *[slice(1, 3)] * size)]
            table = view.reshape(-1, 2**size).copy()
            fixed = np.array(list(np.ndindex(*view.shape[: 3 - size])), dtype=np.int64).reshape(len(table), 3 - size)
            least = 0.005 * table.sum(1)
            for _ in range(10):
                amounts = (table[:, None, :] / products[None]).min(2)
                best = np.round(amounts * merits, 13).argmax(1)
                amount = amounts[np.arange(len(table)), best]
                amount = np.where(amount > least, (1 - SAFETY) * amount, 0)
                table -= amount[:, None] * products[best]
                place = [None] * 3
                for column, x in enumerate(others):
                    place[x] = fixed[:, column]
                for column, x in enumerate(axes):
                    place[x] = count + np.array(choices)[best, column]
                np.add.at(result, tuple(place), amount)
            view[...] = table.reshape(view.shape)
    result[:count, :count, :count] += rest
    return result


def check_split(law, result, shares):
    count = len(law)
    spread_types = np.zeros((len(result), count))
    spread_types[:count] = np.eye(count)
    spread_types[count:, 1], spread_types[count:, 2] = 1 - shares, shares
    joined = np.einsum("abc,ax,by,cz->xyz", result, *[spread_types] * 3, optimize=True)
    require(result.min() >= 0 and (joined <= law * (1 + 1e-9)).all() and joined.sum() > 1 - 1e-9, "the labels must reproduce the law of the types")


def read_certificate():
    data = zlib.decompress(base64.b85decode(CERTIFICATE))
    count, extra = data[0], data[1]
    types = list(zip(data[2 : 2 + 2 * count : 2], data[3 : 3 + 2 * count : 2]))
    shares = np.frombuffer(data, dtype=np.uint8, count=extra, offset=2 + 2 * count) / 10
    labels, start = count + extra, 2 + 2 * count + extra
    numbers = np.frombuffer(data, dtype="<u4", offset=start) / UNIT
    active, numbers = numbers[: 5 * labels].reshape(5, labels), numbers[5 * labels :]
    capped, numbers = numbers[: 5 * labels].reshape(5, labels), numbers[5 * labels :]
    top, waiting = np.zeros((len(CLASSES), labels, 3)), np.zeros((5, labels, 3))
    for table, used in ((top, [exits for exits, _ in CLASSES]), (waiting, WAITING_SLOTS)):
        for number, slots in enumerate(used):
            for x in range(3):
                if slots >> x & 1:
                    table[number, :, x], numbers = numbers[:labels], numbers[labels:]
    require(len(numbers) == 0, "the certificate has a wrong length")
    return types, shares, active, top, waiting, capped


def check_certificate(types, shares, active, top, waiting, capped):
    require(all(0 < left | right < 16 for left, right in types), "every type must fit into four heights")
    require(types[0] == (0, 1) and types[1] == (1, 0), "the first two types must be the single sites")
    require(0 < shares.min() and shares.max() < 1, "shares must lie between zero and one")
    require(0 <= active.min() and active.max() <= 1, "activities must be probabilities")
    require(active[PLAIN, 0] * top[0, 0].min() > 0, "the first column must be able to start")
    require(top.max() < 1 and waiting.max() > R, "the largest strength must lie between R and one")
    require(capped.max() <= R and (capped <= waiting[:, :, LEFT]).all(), "capped strengths are too large")
    for kind, slots in enumerate(WAITING_SLOTS):
        require((waiting[kind] <= top[FULL_CLASS[kind]]).all(), "strengths must not decrease at the top")
    for number, (exits, kind) in enumerate(CLASSES):
        used = [x for x in range(3) if exits >> x & 1]
        require((top[FULL_CLASS[kind]][:, used] <= top[number][:, used]).all(), "strengths must not decrease with fewer exits")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    types, shares, *numbers = read_certificate()
    check_certificate(types, shares, *numbers)
    policy = Policy(*numbers)
    laws = type_laws(types, mirror_types(types))
    laws += [(1 - share) * laws[0] + share * laws[1] for share in shares]
    surroundings = Surroundings(policy.strongest, Window)
    checked = sum(left.shape[0] * right.shape[1] for cases in surroundings.cases for _, left, right, _ in cases)
    smallest = 1.0
    for label, law in enumerate(laws):
        split = split_into_labels(law, shares)
        check_split(law, split, shares)
        slack = min(policy.slack(label, split, surroundings).values())
        require(slack > MARGIN, f"label {label} fails with {slack}")
        smallest = min(smallest, slack)
    print(f"labels {len(laws)}, inequalities {checked * len(laws)}, smallest difference {smallest:.3e}")
    print(json.dumps({"interval": CLAIM}))


CERTIFICATE = (
    b"c-rlIWq4J`+V-7fFPT|u?GQXT4X%OUQmja^0>$M}tWezD0>wQPYmwqwoZ{{h3Ir$+T!WPo99sD9ok<!XJ(OPUd*1K#dVkC{vShEBearLgHM@v_mlu2hA1^O2"
    b"Z)h4IIOOs&4Zz@_4=f8_x{u3C)4Y6qyfw|+O9(F?)60ghFAQ&QLo>akkM1pmx0hjfX+A!h<?U@5rkC6D^0Itv&GwO&>E#F?A7Qz?9Zd*LlbY@_d`xfQ^>mbl"
    b"bZZ>UXy8W6pKW;0a$x@8VAm-JdD^>i^<Qoj@9f4`b=+8H`C@PtH$tkp;Xlrep`F}Vo6Hwox47YZ-i<qkFTU{i#Q>Kt&K_`MN02XymwdC_d*#N@XWTe<%8iwY"
    b"eGxxH?6JH4Z=QRyfG@uOFz!A6N}0CYM!{STP875ewAsPq8x|)1<luH@8!xlDA+K0(oFAMlw!P>ZC#r66!-;d>i`U#Zl<Dt%*8fylk<X3v`Q4})=*Ecvchp$>"
    b"M{15Er0Q26?nZ`P7P4J*<H8U(8s2fRCBzNC=<jb@7GLD!_jUO@H~M8(W1naDMW1bMwB;J+%c91*aBNL}Uu=)>i~7-H=koYscrjn($rt-fr-_|m$K7$B^%Tz$"
    b"AFBGV%=vDi*tX}hW7=5?s=7~M2geFJ$lt<2x(FM2zjDxZqK!JK+{jze#`p&6**@g_BJa3SsJ<JupTs_IBdB_d=8L1bR6EHvb-Z#TH}V%%V=dRaktVk<g1%M9"
    b"E?sdW_bb(Yx?9!7wz{z>EcV{x54*8#uj+Td@#Y#0h*13<Cu7G`#aDH%=;wHp?eE3UupH{MtX8V-8_$ioY{$FqpthsV={etx5oaA7PUDLb4;);eo}@cLEr`b3"
    b"p&o9$7_Hi$ed@;SJ#HK;??%SF)SORvY?3-Qp|Pq<^mAj#1UFvgSNCtvH3|$?$FeS0_2~Pmz7pNv$a_3bqs}*fR$~|AseVL)xbw>WmVV7C6!)AO{GJO&IJoiB"
    b"jph3tJSgFdCHWm(Vm+#ZgAV*|2esFbW~LEUF7z>eYyVSAx@|fNOx4jKLdW{CI{a4aIKM#0qG~#<_BsZHX?QWng{67a`5XN8fBc$c%c3K3cMbLKYuK_&L!Jg2"
    b"!qe-xmPSLaZaT_j*RXAg_K#nO*GuL_I)<IraiFJ;2!=c@E9fX!z<`xP$Nc677T?kEEW#T#4k>(89iky=h`QE2Q>|5cD=u~pP5tl1Q-M$yt^{Z(-`Rx-;w3DR"
    b"3xjuS=+xAOTd8%7Yrt{S2bcP)^9LN&&|#ozdlgjkUg;Ni{*@2>_pZr_+b-1FL%vLOAzfY_Pja~snO(=F#4c1asHvvwH;uhINJeRFWLbd&g=Ey&CCiSg#|PUO"
    b"{7j&Mmq5MU4mNyjqDvAB7j_5?t8HSd=0?{<5<Uqm44)~GeyW8dnJlEACGfA0EL02^XgbKkOa|qbM@Y2)Tp(Vk8>#BpC>JSEbd!Y}Rb|vQQz}c$zir{nD*-2+"
    b"jhT}yw90EC_hlRXS4*rIXCtd-VcAt16@HS~&HL^<W+9}ag}{e4+N85^%(2n-Uly+WIZ^j)mDI+E$!#ReYQLApW*n)ZH90eRfPv=E4EP>0uzkFVr||_^O)>GL"
    b"p1>0+pp_8FR9T=>TY)cU3w(0IMDO|n-OEU%jwjJJfy8uQi9uN;ZiWdoO2KwkiQ8PurjsRxjFQ;YMWX(6iB7tOd{ZSd2TGjiD3NKa#I*eq9}kw;dRn5`QHed1"
    b"BnJ1AxN%aV{{^*PF~vWN^+x|)rD_oi2|ict%%v=}o2_BvR1MA?4ZVXj?3t^fR}BqY>uG3l(}fp2{%oei$dc?AG|)H5LCOsRSz1a|P3d4-0yFAfLu;C7d|sfk"
    b"F0eDbK(ihWUiDJXxy!I|p^=Dczv!dtpXy2^=DZqZw(#vrf#;lO?dAe$kE!Fs4aU_!3(V~#(dVg!99ISQrnK<&uM%I?uu$t1*YO(*p<GX&NcB1XbtG!EvSAV{"
    b"<x|_}^sPkmFKi51WMS_B3*pQF-KQj;wYCwl-@-TTZ9I7-(QB%W=ZkGTJ#1t7d>cJS8F&_|<6spNC)()f;xBOfjE1u>O!T;{VSg=wQUf&@^9@|*XZQviI8}qs"
    b"UP9vR90OVWY#e4CFoYSWTOuQ`-?7KR!m1`h0xWbqsJOE;u^T=7B?39GSqphja_34m3qIu52jvxaDl*r+7|%i@;$+MhiaS3vurY!2&dS{4vri=^<y73sb)S8g"
    b"M3(e6M)O{Y3v=ynDDHePMRCV3LUG3$W})Os3;jQ_5cWiIXCj~bLNg1M6DjVrByTRI;rivUk@yE4S?B54a978%={gp#(~<K#9gS=2Sn;Kf4qTs!<1`!}rD60C"
    b"1HE1`Mmb?%$s`jWBo+8!s)>~i1#UUil5zsgYYLp{B#?i;z{&F_1~paO$(>l@qa+eG*QH%9i6mTuzUd_H=9bW3D(-9vkr>`v;^17x9cz}v^1KpZ-6T$KmneH!"
    b";?OXOj^`y7k}ogGt?K<G5}xI}uSlfGuJE5EyW&or=zdYw6Ip7rB+IGBGO*6W(jvR!&Wtt|QnD{9SXe(#!vgYV>tYQkq+!kq4MBA^9Q<5Eg8MF9TcDv^u)@it"
    b"DH2}9Nk-1QadFONu7SY#HUw)yob0qEN)jiVh?D8W-6(!`@&f|(8<<!_oSaQ5v646$wnSh7zuRVfhGOf<H{xVExv^t7@j{$LaIQyME1b-)Z=))4Qh2L{A~mVK"
    b"oI`zTZOBi=n2$tj=I;xpu}z%xyvf{tlSE$P#4;_IcWmq+H<FGd_K1_^#L2hB$r7&Dxp+1riIXwJNmf2bTVf=Fe2WaUvH75m>cq(t;^aPY@(XeD5pnXkj*gAQ"
    b"NtH87PXfzpI8##T$?%;5mpjmd0vyyzZlXKynUeGFcURDt1<Gd?I6urmjo}hcIEVO&Y;2)coFG^74i>n<dSQKuN+-zwJQlwCUZCN136t8K?}R{3UgKGh2M_2s"
    b"JtUS<j{<HBBq0~qd0VL4&_ekO0^MeiAI}9=KbFYGYf?0nsM5~H?F|xj0&KLJPyKCU<IxKG*-#6|O&c1ucrkUP$sr2^I@!4Tlo~$UM)~D7^e`JQsVjpQ7$|;G"
    b"N0aI%igYKB(g=*atzjm4@s#xp&c)+9herQ*_)ev0ZamAT>MwG}^_fqyzuDha@=f0vK41CH5OO3Bxl?Mb2H)BmdVa2a=OH=OemOZ&UinV$Lb1N%n@;)8t!#09"
    b"XT^kA-zk&$&-+fL6tTWjoO<|sz7sGbuJ7z?r+g=4fbyL!ZR7e*?v8Kz&b1kD`c4mOLFH>YUVUm}HskvjnFLDT($JMS@%YX+?ZrFwq?F&^t0(>Z{=A-)<h=$J"
    b"iq(@W@1ZA=3I3X%?2h)GDfFH5^qp#92IfrUJh^V;zcsO!7%1cxs8&W`Rc(O`odrfOCLhk4s6^jsS4rYi`cBTI62s^_<8w%CI4!U!K%!e7e(%51hq>N;$4ca*"
    b"etb{g(S0r4pDmF;zl_q9-a9029iXm_P~4f#?>jv?R%4)qAAM&W^=LZrT9<1!oOM6eGKYmntovtIp0a>tGmlMWNzQgDj?ZWNSuw6(TMJp)A6u3jqVHU#?}RPX"
    b";3ju+(07W`cMNhTDSgM6;|~|bYV64TaW!_vA872<w=}j*_E?SW8l*IK!?jqA&Ha|f*7JL}#?F2ctFa|ID2<&Lt+5-Zu|1dnvBpk#O=E|U6J^ipSV@f?(v3NC"
    b"fWYqij75lnb=Ni2XeoZni?=Yoiph&L(~QcC3qF%kd2#hmEu18FS}bCoL%e(P;w8N;>~Cq}*h1z-p5J&|P<wwRXNaAv*SHodsFkCLt)}EL=XgETM)ia?_LD2!"
    b"x|>n!@?$m!H$nxvlIIVrF(%n7ak+}bkEd*O^de6(IXFemUC(79=a&xd5jXSC+1Pr7_$f}k`$pmtbECnG?JBRaaL3od=if_wn9audc@|P<aS+V7=MLlDe*J9>"
    b";Iq6>UOXb6hVCC}*wENO!l4G%1{&x;-az>_CO#Wr;=!*bo<YDbzKKNhO_Yd7-TO$O`p@ilFyY6z%R9M**eo#clEC_>0=1S2)Y&Dl*<_B!nC)&mdJ{b*SFl8d"
    b"iW0j*B?hcxjNU*Z5w&yI7KuFMQsc6W{Wzyhhlqv#EaX!D#nkHcN@x2Mi!wv3r<7xUIUu!#kJHAEovTHT6lD%sUiHHpFuwhoIpPFr_FxNLa%xD(Jf~cK4efH!"
    b"Z*pmvnpVSCWi*6xtv0@NVb3o*2JUv@^iExU?l8`?gYt*EO^vA9x4VIEjU@gB33;4r<zr*jE%ltqx7i5aDSkKqTGB+-i>k(s<>d2b8%KYuq^{3=QH}QsVT?)c"
    b"zdEG)-6K`qq6g=>K(*&tDpoJG(~hc#Byq5HgoW9?$lC~VJU8!?(ZPLbBe0K+v(+r<<s1Y}Ab*BZW2X^Mi<tL*!5r{M4NdZCxR^{w`}i6rCF5KVxzPWmjzV|6"
    b"vEYP`8G8l77^_U3WMH+giB0tJ{VyceIy%PJq_<6@wtQ#8mpqM}p<~lP>P9~kUoSJz@QH)XtvoO5Y#d{q<`-)J8VUCV;)ZxVdRZVb`CO7Y`$}?ROmD@Vuv`wp"
    b"8Ou!h&c;Ie&Xj`^DXU973a76Mi6!J#%F)ab={pmLIH=0lf8P~;{&5MTjDvHGH&@f6x-*X%xP`F*edg+Bi5B#ie2Xn~<^2WYn}XDxe1mNGkwXcNxzH!0hP^#q"
    b"06o`E=E8~t8m6^$AvB$ispL+{B#d7wYADgdz@5<sItLk;{Ivl$c`=EYi6n0-8PuVqj8T@G2u;XXqC9c&*u=-dCXyABsGFAYD6umAy1-Ar2%Ms>X5S~!nK9ft"
    b"dg?O9AqzPlF@*6Kbz{RZiHaK;lQm`>L+wmT-x)EF&t8G?3VHO?4-zv5Nt7N>A6v$Fo@39bvjYP?8bPd)L+e?lm9uc|0}ID8TIj%jYo4>Au7#(?EqGUE-ox{Q"
    b"8_|<y(T}H)L)4~yxiu^%KEjJ?=*xD6ywp{$(RURzl+C0e(3`v>PSzaPk(RMW3*uxHaS}qDB%^25V+?gGzK-F<$u#DJYnGZQ*wRMLnL2h8CmRQG&6XJGN}TMW"
    b"uY{6QRp~+XpIJCXoE-m30L^T~zap^oxQ*t-$?aFvmuQ^q33Tuc<GB08Njt`Q>8XciEo#qM8@)Apat;TNiIdFv$%~QHSZY#R;v|$_eZQ=O0BTUsJqt^TlOvlf"
    b"R3VpwxPH5XY}_MGzRm6+^GQ!UM0^q_6N!`VM_pK$S;I==WO*<8tv~%Ylzbvi&Scbaw4n>$J_gPnaN)@T#w}du{bNkjWDGK%?OoK9aa{k?)RR45@bkTyzg{+x"
    b"f_$C#K;jgAy8UkYB6&BO=erp*+{x~F7JipJ=FhmvpLL^}>U$l@@gF`^Uc8@pS;w(;S1dH)_``|xUd9g-j#~&~|EH%a2R_i(Ld}KLIo@Ykd^djOSkb*UD&|!8"
    b"X)vC;MLpR^|4EupjSY2dtRKicr?%?foJ7AHWn;}8`rA?s6I*K-5UwF*5n_X06O>p(a0&y~aTgAI8Bx9yzrz3d&UMCUPv|>e`DjtTbNj&m`Oc%{24;r2@SHe#"
    b"m!ACcBCekN(mbx7WP696cw)8~J!$urp8S~ekM-nB>d7zvVLj<U-&s!Fgf%y?V}yYU`3!2bfvg=(1ar<mk~is0fiL_`w50EBr0=x<SfKV(6A}GQlrGHJlD;#7"
    b"SSe25IZ3W$TO-hqzVpyc>{El{cV>J#RN@8W&<f1)CelljZIf6^-|_iOVmN(gD`WLZ<>{lGQ-AtW!Y?`hag6KfJGHk;{NnKxYDnYE>bJE7)UK4&pKHtsKBe#U"
    b"BCkC8MWXr^R?v68Cq~lJclyzHicF_A(su^YcQ(*#Hj+2jnd{UdhsqYz5JA65N&Wbd^&R?7wLj3<EIHq;v8fKdsj;12)7TTy8tYd(R%4I6rLoihKx0E*(^$`S"
    b"9*y;UW{k#G4EcSH#ei6iJ^i(fZX=b(CR?WAdur@TYHVI=Y`auCN>O9CQ)3fQV;7J+G4H%aGq;U-=d~)m8THO9{GJ{4&daO1gKql;O4SkwKJ7%k^U9or&-t0a"
    b"jTJ`J=k`p={FU+CzE1?22?qzLZ8x~K&Eh$*sJF+092D$s<M4ffIYSk9s!w-t>qmh|!$Gpj5>|T)F2-)IA`T{#I~A!ri_cq_Re<07K?mzcN@S&fS35`i1v^Mf"
    b"42@xKwIG#^GmP1?ly;EmhQxKoXn8pPqP&CElIu%7xleyQ$6WAz-gzA`h?x!=Qmi%5jIml3`p!pJxn`S8WG819zM_Wo61aH7M8i`i5-d}`bHPWTtR<p+Cm-|R"
    b"gEs{FykI=XIq%6R@tm>iWNJsjToT)xN*tan5ipvu7`^3Mn8brK%*Q)Qq~jXg+s8b7Dml_xV(x0*iyE-Hw?sFNg)<M%{k_uTd70nT@K!}Eq)%qyR`S@f{Tv%b"
    b"9nV@^^<S~yZxHJ~jN@8Zs77p*>8fEZxszq6h8g6`%flKbQ)j2m*0A833sV{24jk^nguXiJ@p%Hu82II^@|&4u)%%@wolVSL$2HK&@tY<p@pB@-5$O9JWAU-n"
    b"w<7A9E2ewD_fQM}<=_(^bxoQ=zkg2Z&*P5u_fo#&|C#cgTAK6Qv511IzT{S8C-15Lz6=iHHLy{}u#r2!M*Ax+l&-5`+%p$8bA8TTa^V?c*(3X0D3eXY<!~2n"
    b"$MZq!K?Xv}ouTxnv((vrSxs~)s$)x}4e!J{4%TpR`j9|C9f6hS9DILRM{35@4;u^kZcyAwoIxT-R~w0|3k<g%Tx-l6sT(~gp@X%11UBY#kfE22tB(bij8fdm"
    b"IoH9V3-l&>?D-lJl{#Bk%y=b7aR>7piA7&IsCC)GPI~n2Fb6Fe>!&E-An!Fk>re;1m>-1Qv2Zv&^=*fR3Y8pmqRwrj5BqUV9#?g+JtZ}G9=-CQjV+sb-a{AC"
    b"P$Q;JcOf_Rp+<feB68|z!MvxIuYm<_7ff5jlJ4{*&TZmc13mH@_&&lw<!vT@b_=w234{a-9Qw(`v~wmxn9JNPCon?_?D7-1S&+}!ggMMl0uJMsl@A4e&Mpx_"
    b"E*+&N$K&y~<V0HXATWgS7jqiV@3Xfqso&kgxdtN`qn({0(WgDvfwA1u^AfEXv$f%vLC=}Wn9cLf=0q;WU({urI-8pP#N<a-&N)*W3oqF>sPSE>;T^b!&q{Ed"
    b"W5Mi)Ggce<CF9^PEVL}4p$9#<1nWejneSxR@Zm}3JN_C%7Hi0H*M*jj!pREa#Os8HW{hR)XE!mih>j5tZHPoVQV=J#LIuXw7B~^^U<q*&Mx3N?!kA>e!pZCa"
    b">K}1(`%{6T#7Ta}YoZ5p!UPVE9~3BG*g>xTHqt*4I5S$|B$POL6)vFhe4V;-rxQJ>p2UI@{C=4i|1iNp!s`}NaPEzXlQCndNBJET;d(Y7=3p+@O25l|;R73Y"
    b"wp-XvoS63|+7l;5iIWK8WE}OT%4{1?h?6zM$;Xi{WF<~!edB^ZadNzX3u}p!<BU_z+Xm(mCo8|?I*fH;*FYUZs3(gn8mM%|Kwo|rq12O6tTT2ov4wil)|O~?"
    b"%fxBsoTV2De6mzxB>io6QC`RMsxa<8%kQx}+cQ`Ouw3GI_0;3JY!74kGWxg2j4p|zo^v_h$vmex$BVF@kX`i$x3aL6?S4FGRrK|qd}lA)ha1}%5`CY^p5Ht@"
    b"zkyPhMnsQ&&9T(4sHf3>9ooW%lZ-kLXrs+77tmP4K3zjcVrAAH7fv!>8FR=5kw-)G>&kZ?bpG%3ouS3z`c4oz(}H~2TSE2gam}BTJ59))G{5INfy#I8BvQV!"
    b"^se$9jQexGQ=!cNAHEY`#`T?7@f{4K?lgirrxEjmAmXGgaZ(~jT;KUPLitXGBg%I|BHpbhj~~R<lbe4*Pd@AY=k=r)^<-<YxO%eUJ@h0;wOBoQyzl+>WRKJ^"
    b"hukT=(Lj?~2Ab1%Cf_iSYP*Rfz5?;ck!AFqI`>Q*r0=9!E3l8gGnTyR5MLlE^PS1fB%a+9=t`e)J)#cNcl6r=TZo0S<d)uocp?vWFn{St-|0x+jJzz7iN3R$"
    b"zH^tpQ}A1IhrY9BE&KGP<@B8r^qo_i>ARf!7HUKV>P2hT$LTM>dfwx3t=iIe-1MCz9xd_wo<pt-C3o79J08u+>#50|&I1_dQlmDP)UblSlZ#rCfxeT3zLSW)"
    b"bC|v}ccF%UjB{HLdbh?N$@XrI_2eF}Yix$>u^M|Zo6=aBGgf1dXM0m)kCu41#(Lfn$7rnQy0<mf^B(MdHMTMH;>|Z*xYb0%GHUFxk2IX;8l)(|HKE3?%E>tP"
    b"hU>Tev8ikkwLdm(X%qEUno;}MZhWTpwdG}wdf#85$A<z(nCE!Ls!$(mC!_YBGw}Qy8@09wZ1!SoHJ{k3$9P~8aeh?b9{CXbRA6Kz=h&UO33K0(1Btht4s6Di"
    b"yKV|(WxjH!Idgn||FwuYROGXh%Y&MG=0J^L{I|4>gMP$K+FxxXkCZ4xJ~tws(s1tUYcjVx!92LBgRgw4vs-O^m(<3EZVn1FH(qtgM&Xw>N-=+XpZ&4Zgoa|x"
    b"HC#DvAQ^K(|F+DNE1PgVCs&S`NY+YVVsU{sktQ~j5?DJ%;M<l0dRDem2#ony;z@OhyyT3{xGjBJi6kFLgpf<e={Y5XnEwYeE*l`D-kCq=S~d-rcz8jgKsSl?"
    b"oh6Q~k_cWY;qEChb~~@%Nv-FaR-Gb|kREm5sKk=!{Q?~VRlTufTn#p=zu7-kN7cJ)SV+{6YfEqV_!A8e$7uML+=(|uL)ly!hR@XClagGT!x(>^3tLCI;8Vze"
    b"o{1jHH7r`r#QF8a%6tQh$@h>s25t?Nn3YDLObLOL<gX9Mj`btY(+cFjY@p>#Vsi&|Mk8nG)rA`o|6g-XCj?$}rH9g^{hp9J%<1bf|6Mu6#DYDH;WF7sa#tXJ"
    b"2Ilsy=+E?v3S75km8pfPBzm{B(VH6jIX$RTMdsJ@C4!ja1V5FSQrE#<u4@wA#!cok#m`#!q`8Bi6I&R+$41%IHoouaU|Vhr*CT8M`0)Ju%*%7=NI6(T%ZJpG"
    b"Fb(CKYFL$7$LIhJ!v^cv8l-R%uPtMka0C0lG!WRuK-#JbCrM7l;-uMQ6DS{xlSjGZ;w17xEKVvs`ulOxH><))#vBSKg{c?wvsn0u{bM;5PF!sJ@tm1C6;8h6"
    b"b;;{fXX%4wDth)WD4ZlIqi|BBpu)*fuF0(hjNLZ5kZq-g1W!!(_u%@PCO!z1xJa$tf5Akt!8TmQ1d1`nFI1YjCNX%KewUc*(kHo%ob-=SYR)RR8@pyR7nx+E"
    b"$9#IQ;h<_>8{sQ0eC;?`eT%tA9meU@f`OT-9SQl26Ww^x*TKDQ7RIz?yi(XktBp3|6|hl$tb>KTCX6}Yxk3&eoU+lYkQ?>u*tj9w*f!BdnzC*@?P4Pbb!E&r"
    b"2mSLn*jLMq;UjF6-sIpY_2<LJZVVd7XWH!G_7$G9)xnM=2E-K|M=t2to`5k(2(^TI;h#ZA;5-AH{q%S48IFpnqU)GF!=Cordxkw@ukRU-;j?GYa8xW8uIktK"
    b"4FC4qd!%Z=zGv7|d-e>+iP=`GW1fAFp4zkT@$GZk{6XCKPu(;8SIVE=Gwiu0X784#{qOb+N5#;+VxRNh?cMUUe{b)Wr^M{t^0Z&yyA}0Y(J6J_+k3Y>wHb{S"
    b"&)%)K=j++K^?Kj4ckAtQ-e=G7-w~fg&EvKB#M6(7Pdsf;d=m3aG4aW7d+=_mW1jdV>ORd>?TJs`o{uL!iF&6Ly-uF^<n41j@yWYz@=uCS{x0skPkhp8IoIrl"
    b"iFxs<Z!nQ56Mb)iM2;{umV}<`sb4Pz2dJ?Zp?p^6FK-|JqjKWapTFksDgpGGli@n<pV9GzIbTEiPTlGT)~3{veyoASFJk}Gv~F(ff0`c7RsU(aI#>OtX%Xx1"
    b"Sbk=CHe3CtX&2k&7`wTm#}>2h$o_oRD_K^t>|i;_@`^>{vB#`SvwksKU2`z{98X)Hqw1T{{f*JJr`((S=CPP_J$32V+A;Tk{ajD|`gQ-by<490`a5(_dHWsu"
    b"AC>>9y<48Kn0M$=@9zK2JM?#zn0M&^>GD2%w_@G{dbktw9&qhk_1`xScRcR_-{y|zJzxxXYR~!e+_^vZe~&x=wD*9&SKj_T_K(W{)O$eBSj_LSQJ?iEe~*p&"
    b"uYk}04tL(?J>dTX6FHtq"
)

if __name__ == "__main__":
    main()
