import base64
import itertools
import json
import os
import zlib
from array import array
from collections import defaultdict, namedtuple
from functools import cache

os.environ["OPENBLAS_NUM_THREADS"] = "1"

import numpy as np

CLAIM = ["211/1000", "8/25"]
P = 0.32
Q = 1 - P
R = 0.5
MARGIN = 1e-6
HEIGHTS = 6
STRENGTH_UNIT = 10**6
ACCEPTANCE_UNIT = 10**4

ABSENT, ENTRANCE = -1, 0
ISOLATED, SINK, SOURCE, SOURCE_AHEAD, SOURCE_ASIDE, NEUTRAL = range(6)
AHEAD, NEAR, FAR = 0, 1, 2
FRESH, DEAD, PENDING = 0, 1, 2

Site = namedtuple("Site", "name legs exits present spare_legs")
Partial = namedtuple("Partial", "stack has_sink fresh laws options statuses")
Key = namedtuple("Key", "crossing fresh has_sink statuses")

SLOTS = ((3, 2, 4), (1, 0, 2), (5, 6, 4))
SITE_EXITS = tuple(sum(1 << x for x in range(3) if y in SLOTS[x]) for y in range(7))
EXIT_SETS = range(1, 8)
EXCLUDED, UNKNOWN = -1, -2


def canonical(labels):
    names = {ENTRANCE: ENTRANCE, ABSENT: ABSENT}
    return tuple(names.setdefault(x, len(names) - 1) for x in labels)


def merge_labels(labels, a, b):
    low, high = min(a, b), max(a, b)
    return tuple(low if x == high else x for x in labels)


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

    def move(self, layer, following, source):
        key = layer, following, source
        if key not in self.moves:
            result = defaultdict(float)
            for grown, weight in grow_layer(self.states[source], layer, following).items():
                if (following, grown) not in self.rings:
                    self.rings[following, grown] = close_ring(grown, following)
                for target, factor in self.rings[following, grown].items():
                    result[self.index(target)] += weight * factor
            self.moves[key] = np.array(list(result), dtype=np.int64), np.array(list(result.values()))
        return self.moves[key]

    def flood(self, entrance, indices):
        while len(self.flooded[entrance]) <= indices.max():
            known = len(self.flooded[entrance])
            images = [self.index(join_entrance(state, entrance)) for state in self.states[known:]]
            self.flooded[entrance] = np.concatenate([self.flooded[entrance], np.array(images, dtype=np.int64)])
        return self.flooded[entrance][indices]

    def first_layer(self, layer, entrance):
        labels = canonical(tuple(c + 1 if layer >> c & 1 else ABSENT for c in range(4)))
        law = close_ring(labels + labels, layer)
        targets = self.flood(entrance, np.array([self.index(state) for state in law]))
        states, position = np.unique(targets, return_inverse=True)
        return states, np.bincount(position, weights=list(law.values()))[None, :]

    def next_layer(self, states, rows, layer, following, entrance):
        moves = [self.move(layer, following, state) for state in states.tolist()]
        targets = np.concatenate([move[0] for move in moves])
        if len(targets) == 0:
            return targets, np.zeros((len(rows), 0))
        targets = self.flood(entrance, targets)
        weights = np.concatenate([move[1] for move in moves])
        sources = np.repeat(np.arange(len(states)), [len(move[0]) for move in moves])
        reached, position = np.unique(targets, return_inverse=True)
        cells = np.bincount(sources * len(reached) + position, weights=weights, minlength=len(states) * len(reached))
        return reached, rows @ cells.reshape(len(states), len(reached))

    def inner_half(self, entrance):
        current = {}
        for first in range(16):
            if first & entrance[0] == entrance[0]:
                current[first, first] = self.first_layer(first, entrance[0])
        for height in range(1, 4):
            pieces = defaultdict(list)
            for (first, layer), (states, rows) in current.items():
                for following in range(16):
                    if following & entrance[height] == entrance[height]:
                        reached, image = self.next_layer(states, rows, layer, following, entrance[height])
                        pieces[first, following].append((layer if height > 1 else 0, reached, image))
            current = {}
            for key, group in pieces.items():
                states = np.unique(np.concatenate([reached for _, reached, _ in group]))
                width = 16 if height > 1 else 1
                rows = np.zeros((len(group[0][2]), width, len(states)))
                for layer, reached, image in group:
                    rows[:, layer, np.searchsorted(states, reached)] = image
                current[key] = states, rows.reshape(-1, len(states))
        return current

    def outer_half(self):
        laws = defaultdict(dict)
        for third in range(16):
            labels = canonical(tuple(c + 1 if third >> c & 1 else ABSENT for c in range(4)))
            chains = {(): (third, {self.index(labels + labels): 1.0})}
            for _ in range(2):
                longer = {}
                for past, (layer, law) in chains.items():
                    for following in range(16):
                        result = defaultdict(float)
                        for source, weight in law.items():
                            for target, factor in zip(*(part.tolist() for part in self.move(layer, following, source))):
                                result[target] += weight * factor
                        longer[past + (following,)] = following, result
                chains = longer
            for (fourth, fifth), (_, law) in chains.items():
                for first in range(16):
                    for source, weight in law.items():
                        for state, factor in grow_layer(self.states[source], fifth, first).items():
                            state = canonical(state[4:] + state[:4])
                            row = laws[first, third].setdefault(state, np.zeros(256))
                            row[fourth << 4 | fifth] += weight * factor
        return {key: (list(law), np.array(list(law.values()))) for key, law in laws.items()}


def join_entrance(labels, entrance):
    for c in range(2):
        if entrance >> c & 1 and labels[4 + c] > 0:
            labels = merge_labels(labels, labels[4 + c], ENTRANCE)
    return canonical(labels)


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


class Block:
    def __init__(self, type_of_mask):
        self.transfer = Transfer()
        self.outer = self.transfer.outer_half()
        self.joined = defaultdict(lambda: (np.zeros(0, dtype=np.int64), np.zeros((0, 256))))
        count = type_of_mask.max() + 1
        chance = np.zeros((count, 4096))
        chance[type_of_mask, np.arange(4096)] = 1
        for site in range(12):
            present = np.arange(4096)[np.arange(4096) >> site & 1 == 1]
            chance[:, present] = P * chance[:, present] + Q * chance[:, present ^ 1 << site]
        self.type_chance = chance.reshape(count, 64, 64)
        self.inner_place = column_masks(4) << 0
        self.outer_place = column_masks(2) << 4

    def closing(self, key, states):
        known, matrix = self.joined[key]
        missing = np.setdiff1d(states, known)
        if len(missing):
            outer_states, weights = self.outer[key]
            added = wholly_joined([self.transfer.states[state] for state in missing], outer_states) @ weights
            order = np.argsort(np.concatenate([known, missing]))
            known, matrix = np.concatenate([known, missing])[order], np.concatenate([matrix, added])[order]
            self.joined[key] = known, matrix
        return matrix[np.searchsorted(known, states)]

    def cluster_law(self, entrance):
        law = np.zeros(1 << 24)
        for (first, third), (states, rows) in self.transfer.inner_half(entrance).items():
            layers = first << 12 | np.arange(256) << 4 | third
            law[self.inner_place[layers][:, None] + self.outer_place[None, :]] = rows @ self.closing((first, third), states)
        return law

    def exit_law(self, entrance):
        chance = self.type_chance
        count = len(chance)
        law = self.cluster_law(entrance).reshape(64, 4096, 64)
        near = np.empty((64, count, 4096))
        for c3 in range(64):
            near[c3] = chance[:, :, c3].copy() @ law[:, :, c3].copy()
        del law
        near = near.reshape(64 * count, 64, 64)
        both = np.empty((64, 64, count, count))
        for c2 in range(64):
            both[:, c2] = (near[:, :, c2].copy() @ chance[:, :, c2].T.copy()).reshape(64, count, count)
        return (chance.reshape(count, 4096) @ both.reshape(4096, count * count)).reshape(count, count, count)


def column_masks(heights):
    layers = np.arange(16**heights)
    masks = 0
    for c in range(4):
        column = sum((layers >> 4 * (heights - 1 - h) + c & 1) << h for h in range(heights))
        masks = masks + (column << 6 * (3 - c))
    return masks


def shell_halves(exits):
    def site(y, legs):
        wanted = SITE_EXITS[y]
        return Site(y, legs, wanted & exits, wanted & exits != 0, bin(wanted & ~exits).count("1"))

    return (site(0, 2), site(1, 3), site(2, 2), site(3, 3)), (site(6, 2), site(5, 3), site(4, 2))


def fuse(sites, blocks, a, b):
    if a == b:
        return sites, blocks
    low, high = min(a, b), max(a, b)
    if (low, high) == (SINK, SOURCE):
        return None
    return tuple(low if x == high else x for x in sites), tuple(low if x == high else x for x in blocks)


def simplify(sites, blocks, names):
    reach = defaultdict(int)
    for name, label in zip(names, sites):
        reach[label] |= SITE_EXITS[name]
    numbers = {}

    def rename(label):
        if label < NEUTRAL:
            return label
        if label not in blocks and reach[label] & reach[label] - 1 == 0:
            return ISOLATED
        return numbers.setdefault(label, NEUTRAL + len(numbers))

    return tuple(rename(x) for x in sites), tuple(rename(x) for x in blocks)


def transform(law, change):
    result = defaultdict(float)
    for state, weight in law.items():
        image = change(*state)
        if image is not None:
            result[image] += weight
    return dict(result)


def open_bond(law, depth):
    result = defaultdict(float)
    for (sites, blocks), weight in law.items():
        result[sites, blocks] += weight * (1 - R)
        joined = fuse(sites, blocks, sites[-1], blocks[depth])
        if joined is not None:
            result[joined] += weight * R
    return dict(result)


def fresh_extensions(partial, site, names):
    start = [transform(law, lambda s, b: (s + (99,), b)) for law in partial.laws]
    drafts = [(partial.stack, partial.has_sink, start, site.spare_legs)]
    for leg in range(site.legs):
        following = []
        forced = leg == 0 and partial.fresh
        for stack, has_sink, laws, wall_legs in drafts:
            if not stack or not forced:
                following.append(((), has_sink, [transform(law, lambda s, b: (s, ())) for law in laws], wall_legs + 1))
            for depth in range(len(stack)):
                if depth == len(stack) - 1 or not forced:
                    cut = [transform(law, lambda s, b: (s, b[: depth + 1])) for law in laws]
                    following.append((stack[: depth + 1], has_sink, [open_bond(law, depth) for law in cut], wall_legs))
            if not forced:
                for kind in (NEUTRAL,) if has_sink else (NEUTRAL, SINK):
                    label = SINK if kind == SINK else 60 + leg
                    grown = [transform(law, lambda s, b: (s, b + (label,))) for law in laws]
                    joined = [open_bond(law, len(stack)) for law in grown]
                    following.append((stack + (kind,), has_sink or kind == SINK, joined, wall_legs))
        drafts = following

    def soak(sites, blocks):
        joined = fuse(sites, blocks, sites[-1], SOURCE)
        return joined and simplify(*joined, names)

    for stack, has_sink, laws, wall_legs in drafts:
        options = partial.options
        versions = [transform(law, lambda s, b: simplify(s, b, names)) for law in laws]
        if wall_legs:
            versions += [transform(law, soak) for law in laws]
            options += (("wall", wall_legs),)
        yield Partial(stack, has_sink, True, versions, options, partial.statuses + (FRESH,))


def extensions(partial, site, names):
    closed = [transform(law, lambda s, b: simplify(s, (), names[:-1])) for law in partial.laws]

    def attach(label):
        return [transform(law, lambda s, b: (s + (label,), b)) for law in closed]

    yield Partial((), partial.has_sink, False, attach(ISOLATED), partial.options, partial.statuses + (DEAD,))
    if site.present:
        shared = bin(site.exits).count("1") == 2
        labels = (ISOLATED, SOURCE_AHEAD, SOURCE_ASIDE, SOURCE) if shared else (ISOLATED, SOURCE)
        options = partial.options + (("slot", 1),) * (len(labels) // 2)
        laws = [law for label in labels for law in attach(label)]
        yield Partial((), partial.has_sink, False, laws, options, partial.statuses + (PENDING,))
        yield from fresh_extensions(partial, site, names)


def half_structures(sites):
    names = tuple(site.name for site in sites)
    groups = defaultdict(Group)
    drafts = [Partial((), False, False, [{((), ()): 1.0}], (), ())]
    while drafts:
        partial = drafts.pop()
        length = len(partial.statuses)
        if length < len(sites):
            drafts += extensions(partial, sites[length], names[: length + 1])
            continue
        key = Key(None, partial.fresh, partial.has_sink, partial.statuses)
        groups[key].add(partial, lambda s, b: simplify(s, (), names))
        if partial.fresh:
            top = len(partial.stack) - 1
            for lower in itertools.product((False, True), repeat=max(top, 0)):
                kept = [d for d in range(top) if lower[d]] + [top] * (top >= 0)
                key = Key(tuple(partial.stack[d] for d in kept), True, partial.has_sink, partial.statuses)
                groups[key].add(partial, lambda s, b: simplify(s, tuple(b[d] for d in kept), names))
    for group in groups.values():
        group.finish()
    return dict(groups)


class Group:
    def __init__(self):
        self.columns, self.structures = {}, {}

    def add(self, partial, change):
        rows = []
        for law in partial.laws:
            entries = [(self.columns.setdefault(state, len(self.columns)), weight) for state, weight in transform(law, change).items()]
            rows.append(array("d", itertools.chain(*sorted(entries))).tobytes())
        self.structures[partial.options, tuple(rows)] = None

    def finish(self):
        entries = [np.frombuffer(row).reshape(-1, 2) for _, rows in self.structures for row in rows]
        self.law = np.zeros((len(entries), len(self.columns)))
        places = np.repeat(np.arange(len(entries)), [len(row) for row in entries])
        entries = np.concatenate(entries)
        self.law[places, entries[:, 0].astype(np.int64)] = entries[:, 1]
        steps, start = defaultdict(list), 0
        for options, rows in self.structures:
            numbers = np.arange(len(rows))
            for bit, option in enumerate(options):
                steps[bit, option].append(start + numbers[numbers >> bit & 1 == 0])
            start += len(rows)
        self.steps = [(1 << bit, *option, np.concatenate(rows)) for (bit, option), rows in sorted(steps.items())]
        self.states = list(self.columns)
        del self.columns, self.structures

    def at(self, wall_bond, weakest, strongest):
        law = self.law.copy()
        for step, kind, legs, rows in self.steps:
            apart, joined = law[rows], law[rows + step]
            if kind == "wall":
                chance = 1 - (1 - wall_bond) ** legs
                law[rows + step] = (1 - chance) * apart + chance * joined
            else:
                law[rows] = apart + weakest / R * (joined - apart)
                law[rows + step] = apart + strongest / R * (joined - apart)
        return law


def merge_halves(left, right):
    shifted = [tuple(x + 50 if x >= NEUTRAL else x for x in labels) for labels in right]
    sites, blocks = left[0] + shifted[0][::-1], left[1] + shifted[1]
    for depth in range(len(left[1])):
        merged = fuse(sites, blocks, blocks[depth], blocks[len(left[1]) + depth])
        if merged is None:
            return None
        sites, blocks = merged
    return simplify(sites, (), range(7))[0]


def compatible(left, right):
    if left.fresh and right.fresh:
        if left.crossing is None or left.crossing != right.crossing:
            return False
    elif left.crossing is not None or right.crossing is not None:
        return False
    return SINK in (left.crossing or ()) or left.has_sink != right.has_sink


def failures(context):
    touched = np.zeros((3, 16), dtype=np.int64)
    for x in range(3):
        for slot in range(3):
            label = context[SLOTS[x][slot]]
            if label == SOURCE_AHEAD:
                label = SOURCE if x == AHEAD else ISOLATED
            elif label == SOURCE_ASIDE:
                label = ISOLATED if x == AHEAD else SOURCE
            touched[x, np.arange(16) >> slot & 1 == 1] |= 1 << label
        touched[x, 8:] |= 1 << SOURCE
    exits = [touched[0][:, None, None], touched[1][None, :, None], touched[2][None, None, :]]
    success = np.zeros((16, 16, 16), dtype=bool)
    for x in range(3):
        cluster = np.broadcast_to(exits[x], success.shape)
        for _ in range(2):
            for other in exits:
                cluster = cluster | np.where(cluster & other >> NEUTRAL << NEUTRAL, other, 0)
        success |= (cluster >> SINK & 1 == 1) & (cluster >> SOURCE & 1 == 1)
    return ~success


class Surroundings:
    def __init__(self):
        halves = cache(half_structures)
        cases = [(exits, *(halves(sites) for sites in shell_halves(exits))) for exits in EXIT_SETS]
        self.merged = defaultdict(lambda: (defaultdict(dict), {}, {}))
        self.context_number = {}
        self.cases = []
        for exits, left, right in cases:
            pairs = defaultdict(list)
            for left_key, right_key in itertools.product(left, right):
                if compatible(left_key, right_key):
                    table = self.merge_table(len(left_key.crossing or ()), left[left_key], right[right_key])
                    pairs[left_key].append((right_key, table))
            self.cases.append((exits, left, right, pairs))
        packed = np.array([np.packbits(failures(context)) for context in self.context_number])
        rows, row_of = np.unique(packed, axis=0, return_inverse=True)
        failure, column_of = np.unique(np.unpackbits(rows, axis=1), axis=1, return_inverse=True)
        self.failure = np.concatenate([failure, np.zeros_like(failure[:1])]).astype(np.float64)
        self.column_of = column_of.ravel()
        row_of = np.append(row_of, len(rows)).astype(np.int32)
        for *_, pairs in self.cases:
            for left_key, partners in pairs.items():
                pairs[left_key] = [(right_key, row_of[table]) for right_key, table in partners]
        del self.merged, self.context_number

    def merge_table(self, depth, left, right):
        merged, left_numbers, right_numbers = self.merged[depth]
        rows = [left_numbers.setdefault(state, len(left_numbers)) for state in left.states]
        columns = [right_numbers.setdefault(state, len(right_numbers)) for state in right.states]
        table = np.empty((len(rows), len(columns)), dtype=np.int32)
        for i, row in enumerate(rows):
            known = merged[row]
            for j, column in enumerate(columns):
                if column not in known:
                    context = merge_halves(left.states[i], right.states[j])
                    known[column] = EXCLUDED if context is None else self.context_number.setdefault(context, len(self.context_number))
                table[i, j] = known[column]
        return table

    def expectations(self, laws):
        reduced = [np.bincount(self.column_of, weights=law.ravel(), minlength=self.failure.shape[1]) for law in laws]
        return np.array(reduced) @ self.failure.T


class Policy:
    def __init__(self, mirror, sources, strengths, acceptance):
        count = len(mirror)
        self.sources, self.acceptance, self.weakest = sources, acceptance, strengths[strengths > 0].min()
        self.strengths = np.zeros((count, 8, 3))
        for t, exits, x in itertools.product(range(count), EXIT_SETS, range(3)):
            if t in sources:
                self.strengths[t, exits, x] = strengths[sources.index(t), exits, x]
            else:
                swapped = exits & 1 | exits >> 1 & 2 | exits << 1 & 4
                self.strengths[t, exits, x] = strengths[sources.index(mirror[t]), swapped, (AHEAD, FAR, NEAR)[x]]
        self.open_law = np.full(8, R**3)
        self.emission = np.zeros((8, count, 8))
        for fresh, slots in itertools.product(range(8), repeat=2):
            if slots & ~fresh == 0:
                chances = [self.strengths[:, fresh, x] if slots >> x & 1 else 1 - self.strengths[:, fresh, x] for x in range(3) if fresh >> x & 1]
                self.emission[fresh, :, slots] = np.prod(chances, axis=0) if chances else 1

    def law_before(self, number, exits):
        laws = []
        for x in range(3):
            chance = self.strengths[self.sources[number], exits, x]
            present = np.concatenate([(1 - chance) * self.open_law, chance * self.open_law])
            laws.append(present if exits >> x & 1 else np.eye(16)[0])
        return np.einsum("a,b,c->abc", *laws)

    def law_after(self, number, exits, exit_law):
        count = len(self.strengths)

        @cache
        def exit_states(x, statuses):
            states = np.zeros((count + 1, 16))
            if not exits >> x & 1:
                states[:, 0] = 1
                return states
            pending, fresh = (sum(1 << slot for slot in range(3) if statuses[slot] == status) for status in (PENDING, FRESH))
            chance = self.acceptance[number, exits, x, pending][:, None]
            states[0, :8] = self.open_law
            states[1:, :8] = (1 - chance) * self.open_law
            states[1:, 8:] = chance * self.emission[fresh]
            return states

        @cache
        def far_exit(statuses):
            return exit_law @ exit_states(FAR, statuses)

        @cache
        def side_exits(near, far):
            law = np.einsum("anf,ns->asf", far_exit(far), exit_states(NEAR, near), optimize=True)
            return law.reshape(count + 1, 256)

        def law(statuses):
            ahead, near, far = (tuple(statuses[y] for y in slots) for slots in SLOTS)
            return (exit_states(AHEAD, ahead).T @ side_exits(near, far)).reshape(16, 16, 16)

        return law

    def slack(self, number, exit_law, surroundings):
        smallest, checked = 1.0, 0
        for exits, left, right, pairs in surroundings.cases:
            strongest = self.strengths[self.sources[number], exits].max()
            bonds = max(R, strongest), self.weakest, strongest
            before, after = self.law_before(number, exits), self.law_after(number, exits, exit_law)
            visible = {left_key.statuses + right_key.statuses[::-1] for left_key in pairs for right_key, _ in pairs[left_key]}
            differences = dict(zip(visible, surroundings.expectations(before - after(statuses) for statuses in visible)))
            right_laws = {key: group.at(*bonds).T for key, group in right.items()}
            for left_key, partners in pairs.items():
                left_law = left[left_key].at(*bonds)
                for right_key, table in partners:
                    values = differences[left_key.statuses + right_key.statuses[::-1]][table]
                    products = np.linalg.multi_dot([left_law, values, right_laws[right_key]])
                    smallest = min(smallest, products.min())
                    checked += products.size
        return smallest, checked


def height_images(near, far):
    images = set()
    for turn in range(HEIGHTS):
        for places in ([(turn + h) % HEIGHTS for h in range(HEIGHTS)], [(turn - h) % HEIGHTS for h in range(HEIGHTS)]):
            images.add(tuple(sum((mask >> h & 1) << place for h, place in enumerate(places)) for mask in (near, far)))
    return images


def read_certificate():
    data = zlib.decompress(base64.b85decode(CERTIFICATE))
    count, start = data[0], 2 + 2 * data[0]
    types = list(zip(data[2:start:2], data[3:start:2]))
    sources = list(data[start : start + data[1]])
    places = [(exits, x) for exits in EXIT_SETS for x in range(3) if exits >> x & 1]
    shape = len(sources), len(places)
    numbers = np.frombuffer(data, dtype="<u4", count=shape[0] * shape[1], offset=start + len(sources)).reshape(shape)
    chances = np.frombuffer(data, dtype="<u2", offset=start + len(sources) + numbers.nbytes).reshape(*shape, 8, count)
    strengths, acceptance = np.zeros((len(sources), 8, 3)), np.zeros((len(sources), 8, 3, 8, count))
    for column, (exits, x) in enumerate(places):
        strengths[:, exits, x] = numbers[:, column] / STRENGTH_UNIT
        acceptance[:, exits, x] = chances[:, column] / ACCEPTANCE_UNIT
    return types, sources, strengths, acceptance


def mirror_types(types):
    images = [height_images(near, far) for near, far in types]
    mirror = []
    for near, far in types:
        matches = [t for t, image in enumerate(images) if (far, near) in image]
        require(len(matches) == 1, "the list of types must contain every mirror image once")
        mirror.append(matches[0])
    return mirror


def classify_masks(types):
    type_of_mask = np.zeros(4096, dtype=np.int64)
    for t in reversed(range(len(types))):
        for near, far in height_images(*types[t]):
            image = near << HEIGHTS | far
            type_of_mask[np.arange(4096) & image == image] = t + 1
    require(type_of_mask[0] == 0 and type_of_mask[1:].min() > 0, "every nonempty mask must contain a type")
    return type_of_mask


def check_certificate(types, sources, mirror, strengths, acceptance):
    require(all(near | far < 16 for near, far in types), "the entrance must fit into four heights")
    require(len(set(sources)) == len(sources), "every source must be listed once")
    require(all((t in sources) + (mirror[t] in sources and mirror[t] != t) == 1 for t in range(len(types))), "one of every two mirror images must be a source")
    require(0 <= acceptance.min() and acceptance.max() <= 1, "acceptance probabilities must lie in [0, 1]")
    for exits, fewer in itertools.product(EXIT_SETS, EXIT_SETS):
        for x in range(3):
            if fewer & ~exits == 0 and fewer >> x & 1:
                require(0 < strengths[:, exits, x].min(), "strengths must be positive")
                require(strengths[:, fewer, x].max() < 1, "strengths must be smaller than one")
                require((strengths[:, fewer, x] >= strengths[:, exits, x]).all(), "strengths must not decrease")


def exit_laws_of(sources, type_of_mask):
    block = Block(type_of_mask)
    laws = [block.exit_law([near >> h & 1 | (far >> h & 1) << 1 for h in range(HEIGHTS)]) for near, far in sources]
    require(all(abs(law.sum() - 1) < 1e-9 for law in laws), "every exit law must have total mass one")
    return laws


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    types, sources, strengths, acceptance = read_certificate()
    mirror = mirror_types(types)
    check_certificate(types, sources, mirror, strengths, acceptance)
    policy = Policy(mirror, sources, strengths, acceptance)
    exit_laws = exit_laws_of([types[source] for source in sources], classify_masks(types))
    surroundings = Surroundings()
    smallest, checked = 1.0, 0
    for number, exit_law in enumerate(exit_laws):
        slack, count = policy.slack(number, exit_law, surroundings)
        smallest, checked = min(smallest, slack), checked + count
        require(slack > MARGIN, f"source {sources[number]} fails with {slack}")
    print(f"types {len(types)}, sources {len(sources)}, inequalities {checked}, smallest difference {smallest:.3e}")
    print(json.dumps({"interval": CLAIM}))


CERTIFICATE = (
    "c-rlq3wTu3wa3>a8D{33$vYvBnI!X$f?7#^V9`=vh*0W{Mv5(>$hAeUinU)*sE7~nf`}sDEuV;1@3mA#6s<4BOT`C8Ew+4Cty;15(PFhwK+E-kdS`N^iM`cc"
    "oSC!C*}v}x`y?}ytn7Wx+5ffHew>37ek<hnhf2!rveHnf)K_i?OD%u6H0-l&pRXbiEGxH5O8x%QfX^2Qm6U}_2ly<1up|&DsT8U7g-e4WpD*MuDe;$<`h7ls"
    "X_;?;En@phOMMauh%e|X3yFmMB7R?q&nKm&;*;#Z>~9T(>~KX@O?^XSQ>3*mkxIAkIe4#q_8s!&{SP>B=&<{bvL!ahmZ5K3@}2M6GId#4a<Ao%Cr`8GD|5mU"
    "%D%U5q%9-c!!r0pTfVu?mhby*nKH$eeShw}mOGC6i!JMK4EMbE+P~Uz`JjLP`87Yz@AG$rZFx2O_rJQvlI}xnxnQx~^IGos?4`DppXa<6j@oknKDJEA*6q=k"
    "ZE1YZlF$^Vo)bQ<@4dgXWuLj9tZ(jjO+LW+9Z&85$=`or%$BBe^ZWg~`}y5%pYw;<^1H^c{5fgMk0#l2-(=_OQNgf0H83nSUC#ICe8ZNXU6`%wYnJ?KmMupu"
    "vE;W;SrWC%<=7`JS@lL(9=_O?bN?Fdd9USqOXf9&<&tve@A)X(1{-{~9K1FxiEWmgd~fgdkbCdwotC`#fGtNqW673dEjjUNOYH1%_H$tw|2<2-zQdM7-wR3o"
    "Lt#mtX371VL$YFP_V4-7lJqOKeC=LKZWCK>y(KKCzF^5Ii?a3H=v<$<_YQo~l4tJAelGj7)<RqMj9YU3zP3y{Fx>N6?znA%EpKPrBKO{NA7%fZmA1V3m?ft_"
    "5|S&%TJp8SLUPJ}<vp+Ej^iH+$@ZFZ+3Q&6y#;q=+xkJP=X%?4wk7f>OD?<GmaG2Dl3|OS>n(RZ<ldWdizSnvwPf%rOUBK%W%x;!>~oVP^Gn0BVTE%XeTgm6"
    "SDg1wnq|q$+3RfaIOp%b@tu&|mHqv<91xZ%V=Vdh-eK8!rStc{y(1)lT40I)2wTou8<H!hS@MTRL-Ou<mh63ASRR@ll0E-y%YJW!Wb-8F`>jug<gD!9ec73o"
    "eAH&kn7@W(|C=p&^e$WOIo^^7v&W?^wsb9Y-aEI`k|W;8w%g&BoS!}4r<GZ<_&`gp`>7?b40VoE7F)9EYUjO<tgZbbmMp*6lI;(NWbU4pJo&3&PdkpC;k4)0"
    "|90B*ppW0X<LhBLa&$=6?PbY?cY|`?#*qAQkR`Vd56SB6wQze?_S}aox%!=;WcCTkiP@jO@$Qf`KM<7eX(72e9L%<nEfa4K$zj=hC47HSu6aFsy`P=^`(F;o"
    "Eg@U}dQSFpj|61USs_{ba6o>Yu;rCEf+AnFWI%gB-fVTguT2Kz_Agm-NJG}{nt%+e3yD8_EYJ3{o30H?<8Vt}8WNCniSzvnsetTTlWogUAsO+_pmc^qGVJVt"
    "{N+eX<{lO5IUaO;P-dnq`MqRqpAeAlW!Y<bOHjVw6qFC{3Cd&N2#A%n`NKa3<<Qb>|J#uL`^znP?CPK_-7g>)XaDAxjtR<HYqNDZDkwjBG$0GJZTHI7fHeO+"
    "B)^#$ka&|NFKiCTdB+4~`H>;{!TAB1Q5}${&I-s)RRMV`ko_G)1G3`9pzQO?0NGZWJvVy<<lDa)AP1iwl&kIx$k+=5(td70>Yo@O_uL+osW%5?!}UQq`htL5"
    "`IBs2M+W5iiw4M&vxBnN34XcqV86W4<d=$azkIhLAkQ4(morMTfA3fPvih9?GV9GU*>Fag{NnThQq}H0<1*ti8g{`ghNeuYWoN20)%OVA<eIcu^}RfxWB0jI"
    ">;j;_=r8orkwkydLG(9Y8WTEpXU25wZi#P+(|ZEs$LhM(btcvK!&s)(gnC|-nBUVgFO4pZa+MdKP1QPfZ&lLY!3~2OIO_o9pLd5>{luZfzr?@9zW~7a5#vYj"
    "`I%wZ*=76)|Jh6a^WIALFa9$C0GLeBu+<t**gAIa73=~4Krh>q=r1~m{^pA>=~KCrx)L*0GFa;~>se<FkS7c478*7Gd17p0%#fNkIi+)i;<CJ9xypRtmt(X&"
    "K!0V8Ve>aki+_dqm-v_X7XSdDpxl-2FiHm*Kf-@5220XQR950nRT}>tk{ZIg7ytk;7Un<W$KpQ&0JsnHpV2||m+@c5e*xTw`OluMDf6FQg!#_^u)8q-+1v3T"
    "^Ph=-iGKkA016B9pBcx&f6gD~KLY>&m;>{l@ni9y0RY^G`OoMe`pft)<G%pz!~AE@)|C0rF2ek00N7oa|LpB}konKVzr?=)004!B`Ol2w;6LXN^Pd3<5btN9"
    "6}(Kc)r4AhraDu7k5Ej8rG}**RB7ksO8WaCR~10sbYwa*=r8&U{gdGd+5jM5?vDLZ#glE1=+yVDIOiMy@SpLYd)c1Wv3qLMw^cmZU$p4dx2>6;1js*=e+D4_"
    "CH@5f;$Pxl{Ac$#7XKMM#44rP3|jv4sVZ5s?$obaySam*;Ec<RV_mAJ8EQnof&Xj<*QCv=@8tm<yU&$k7XbZ5f1#I-B>IaEqQCjlsI-n?rqceCTjE<70S3sE"
    ")pe_l+W+~(SjLF)--{CSdwS-j(WOzY^5V0pTF36KO8PsvVQ>Ry9f17v?(nLgIF$I8_?P$>02n`F{0KfjGYmVsj341Yd&z&^Tj~DAe}-bf{?A^A^@C7o*na~6"
    "b|3bCMt`CI!v4<y`NRHK008*UCi~Cq|LhLz{|w}x$v*=S{}TTK0P!#JFaEQeu>Ui73HE<>1NMK0;=umTUWfIA;2qfi*&SFv2!Q^gzt9)<e?|w<-~3_!D*)JC"
    "*#Fs^u>Z5Wu>UgvkbnMc*#DXMm-v_X7XTPPV*Cj5f&HKHWAUH+um8;c&)_AP|BU~P{|w}x@t^UZ0nlIc7d{Q<Kcj=_FXO-DuK?VK`On^j`Oogc{AU0l|NPl7"
    "|C#ug_?P$>02n`F{0Q=a`Oo;V_|N^<e`fwO004md1PxoQ@r12o_g=v+008u|J&FFJgXnL*_>w-AJE<!%Qze77KC_;6)&O}jy?T1JN%fr=n;0{srcF-i9HF=@"
    "Z&<D}ANb`MZ4c02S!3Az4b$RZA^s))CH@5f04OMTr8|t$LB@~ppNqkg^b(boxKowJe}|-our3B5Pon9lVJrB5W<<uF^@Hy6ixwTbm$kWPYf-ZIs~j5j-Bza4"
    "&e(-waBT8e!)8!+#nE3VG=n2LcIO&4e*+yve~ZC&$?H^f@YpsDt0l=C^x6RV@$kTh2bxvmsYdwEk0&1Q+0o^h*fY$K^)Pp;<jtO|%|Yt}`DgOa#Dmx+{w4ke"
    "=x>CRVZ-jDq!G_QV*JQm#w$Gy$jwzx<6C;a%7H(LU9T{x=|+|3#J!=Cjoqs;2fa2Fnx&bgtV{JUJJLH0neW||*#&3ayZqU(=;+Llj@`oqy8!4f`U~cA3i^xw"
    "7J+lp=cwqywJPJk6OuXTO~9K}W^s<a|3CT8$KGJ3@6YspBKLZ({N$&r+ROg-nH?Fc=jWpXqejhtj<iNv&8TTj*eRVOc#|0_`uk)}4q6`|KVFXbTTQC(QN+K*"
    "zr?@9zW@M5V}8Ub=SOG@@3J*sXVeT1#*e&hcdgQB_vU6DyP~o?Lq+TJjn6ax82|u`C1}{}I-Z~6ZMy&f{e|sG^cNjOfAfXs{{r-HoSDwMsOnRGI#qp+pZr~w"
    "pYij(_6F9M*PGPF$0v?Ym{HS-O-|_?p}1U9dx^?^$lKd!dw~AR8pHPAFfINS;$Pxl;$Hv&fP!*Yy2B_PWc<k6b|)(BZnh-7M8)z{rSab(sUbWU0N`^oFYT1`"
    "(q`4W+K}gIcEp^r!>H$n9-_1x#T=zk*dqpN?5DaT{ZYfyD%aHsew}v4t~<13S~BP_`iuVdPliX8`YWZUSwCN=V|PRS(pK~cyM?AcS+A1OS)`Ol^0NySK)+>W"
    "(@LY}$1Z4DXvluohc-Ipq3m<wVSX6zMuCC+Gx=xo&)8MBtA$qlJDFL?0R5KlG=HbrtQs?Z<Yj);qGNYICI9(-rR+v^{U23Y8b22Q*-JdmEMx%aHw-nR$LdUV"
    "rurVin_Oeq?8%dqo}cnuDRu$SU-TFHWGM}sy>WQ}9YlW%PovVVrZbgB7q-N=#OXZ&@}s-H+o=7Yw<ns77!SQDF~6stOQTDpT;;{*f=V5`tCjYD9#K1@ma`5("
    "{&{yOC;v?ROZ-dx3jmBCF@6MjFvGC3%lMJE?M_u%Pp9QS@2zzI;y(kx?sKOhPh1>d=al2?IOpDFnPL8Os#?eH$`b5C;Yp+thTXxV4S9a|_ByBBj{bU>SqbzP"
    "9rTXfjVfyNMCO!Or^-r#_f>Ym@Tca*=Edkeq0qdSc+V(BinK&pOsenXc*v0bzE%u$$`u2-tBX%<Q;Etv^9d?<?|sojnht5=tOMl7Sn|)Fjt8&x5&shZ68{2x"
    "5eX;5hV8&%%J>oUH%wq4{xjn^9<sY$Y5wzs=opoGeOIY?u_duN(K+l30fo=Hr&k!VqP;uil--6Y@N^^M1=bIm!JaDmn{3UYVR>_zPCH{4(BDE(mqCBQD_odD"
    "f3b`H=1WW|DtlXL6!wPL4JwwWDP33Cg`)Ub6`d6()%WoDZAG84VmI1<dn)T&5$C(UuerlbRZi&~p}71<xsKf{l=ht-6C4vnkFX2*F|mH6!Z@s6{Ck?xyaM81"
    ";$Pxl^a#7a_>l?BZF0)Ftkd)`kE(dF$>tpRli2kNJ6d(@Ziuz3=+U{+b5-U)<HzDZLw_dOYC<iUf8{2_Qo~XYs<iWRrM%gLTvY&h(~;@OpugxZ^iRIb*#*d("
    "yJNpp@nqX0I`ut^r<VZ${xkmb7l0EY$EdV(htk!&o>>Jz{+awU0P!#JF8~n#693{qyT}No-8S)`p%}cb6c1|o&wHxezul={w{~*}0|0=r+?6(~zTc|RvAd-d"
    "y8r;t%STD{7ac@@^X0(AFcnXBU5ieA$Hqr90t}ER_ayE~P+#wITk1CQ{4UU_^fb+XY16U$jmY5<&N=}3XX0P%68{qa0ssKG#Z<<R@MAq>_j0A{`P#M{RPv&K"
    "Qu1QACjXG6_XL35<IXlS>N&p7DV-yDlVygD4yLMg?5-@qE)<?bDq+|iJlc@?8{6xgay$C#VP+-JUv$trb~mc1(G!_dVx21aocC46fBmU>v3W6iPk{W0v_x7="
    "s_*1@sM(B~t{CW)&Jl{s{na<C#3?D2Z0w2kBWgy}aMl6xV=Vb+PsfAT`iOste~EtqzKDdAVZ-J@nKFLF{0$Qri2uwuj)(02K<R1L6QW~OGD%mdc(En1Ing;$"
    "dQX7-*b?7j)H>WqI%3F<1&b=3(m9%Qe$BGmp!6Ki-y61jjtF)E{Y8KOzbvS7O6Q3FqQB@bI`~DmJ2EvgWzzk-E?TAXJk4L$Yu!nwR+!Xpyc5F5^fJp@m#N&p"
    "@3y_Gl5g*7?lNTl^X6)&++597?p<DpCv~1%TCSUyMSqEZiGPWIi9^XhYu>+YvB@g=XTA6r{RQuET-$MNCe?R#WVRv7KfJ;zhZ~izi>I}&t7$4Lf%a<DusW?}"
    "Yt1yH_6@*)#((w__|NVzY5+bac!#dc$wsWW>WFp3`W~T}{ChlyhUKj)t6>)<b7)xpKq;T|Tq$;;2>o=XBZK~;zmOkaYBj6AqgqF))cEoMI_PD)T}o=ypfrlp"
    "p)#8CYBC<Xu8m$BAU_UB9$?h|S0|^=Fk=5J{AYKWr?eaLY?V>ibxn8FE~@3M1Nmq2&%493<e!OuiGPWI0f6x%;$QsdJh)6{-lm@a%=nSF?S4-w8>{6%M^x<M"
    "KLg~)VF{-^EJ0g%(}Tu;c8`(VMF4>Q{uA~{qQ6jRmbKCb0Qpj<^fZD&&1SXpJIy;(GT%d#o@b3+C@iraKXOuhQk=HHfA$LHO3~nJO7ovrHtN`&QjH#Am;5sT"
    "5dRYYVi)~o{D|=*;$IUn&42Drb*DJ%P-s>u-A7k8=-7Q+=`Na}lsChV#eepS0-C9V(~a<-J5!yhzDMvTd#Xf7$<`bime(phk6?2db^-k@zz9PI{ROXZVahE1"
    "MF-K}Vh~e`%HCEQUAQ53gNo&8O4k*3O=M@$eZ8{!x_XmZbdUJLqVJfyqk6~RW`~Zh57gwo>-(BJ%qw?F=V%6HS#o!cbKm63UH?DrzS{Lw-=A=P{vW;4`(5wv"
    "c4)A6W-8lrRQ=umPkW`e?0tRLXLfz}_n-abS2<3KR{mWbKD*cWzn|Gvo8H&^*6knFH&^-sz5sfJUC57#^&_Ju#lNG;KNJ5F{}TUV7yV`Yi1DMMF}KMnog;XY"
    "Nh;4jdZaN2{v>t_O^MQd^g>j}?n`a^tE}VuR`a)1R!ri@dfV<B$-`ZbL^qW7mToh}pwWdK!_onl`>Xoe`r2Kk`@A1}->CJ2FDX40;8#ZNLNy|hL&NgfO6$C~"
    "l<3%<JfO1Hr21+g(p$RCQ+{#)#btWc^r~GY`s-B=OwtDEFZ$bGxv9pi`d$#ZK;_B9T~#MHn$*sh1r}ABb!825JraGu*IT;o-I2c{f8`-wR@y)3w~c1qN1Ng|"
    "r_o>Zm;5vNXX0PtU*cclU-TFH+xSsBNc%H>1o`q_n_2ZeN9n4<fA)5L4^>*7a%P=b_ivy%pfdj%{~5f*vcxjOp8RmRA^v1{+$p<xKCFlNutmr2zH0Hp1+`|J"
    "Sx0v}2cW;`ub0Rq(O-Z(<KHOyi~bfvkIb?=Q)PFRVd)$y(XUco6ua&aZhtmoQh(Le(A8j;@^5oF;_pg#rFWHXGO1@@vx8a=YBA~T{#Gfka*9$bZ&Ir7sAM{Y"
    "9$^>qV|_%&F8OETU*cclU-SsOj2|(6<UNM;)N^Iq$~LZY?=n<rbnvTcyNcsKdzo96o<?wMvyR<1m2ueS*8gm7R(bvreyq3cu1&8^o77)@XxP4ai;{~Bsqy+c"
    "r(AE;%9y*AMnm7M(6M`;%4(d`qd%+Lsp9E;pri}fb%*oQ=cB*qFZ$b0c}=OdYr{HrpRL!h`cm^LwPz>MBkX!d7s!P}A$dORl+TB03-7Wq)s;4@pERYXT-D%|"
    "s~Wh<i%(fAZ2*NI|6NpR*7z^^XY$Y3CH^J;1>#>QHj6W+^^>Obl+M1fm9>?%CY|3c19j}quGX=8gv$KqvbLns^Cs|P@t^UZf&A4MlVdW+80AsMjCs1oww`s8"
    "9kH=3+`rysAEo^$ZmZI<dz{Ww#4>f&T`K+Lp`|+Qj9qsalo^EnqQB^GKP9EKu6%(~D?g-C-x=vcs%E6oBkX#GR}6c~qc3e%eck8!o|P%L)LmasTX>fbW2Vf1"
    "HqCz?Ug4C(E4a#w&yNh-MQ(M5b6#AWc^i#2X3gIq|4jZFyTrf5zr?@9zff!*Fvf3Z{Ky2ZQkws)<v+ima{uB#V;BD!{~10bv(d96W_;Cg)wG3oxh{Sk&u8~A"
    "S0t`T&<X(kH3~K>{zZQQ{RIH@*L`*<<y9_I%6mT&)v^2I<||b8uWKpOsV{Z`|2coUQ{5?(>T8<+d}*VO-G5Ws59(H>`d(du9$^;%h<}NHiGQ(+{u2KJ@h<@2"
    "KYt$1P<oD7T4~>{6-vGH7^QdtKi1oJeeJb|%&hN-Ic0}YD<@1FKf1T^-bRz^tHmv}GT=W0`U~i<>)cG15YXSenX5FKvQep*+|;IHR~mFi+LtTs3xQp?Xfh<f"
    "LH-K=*?TN#(6QUqTx<(veaha~j#RpP%bU<6?2>;5ApRx(CH}=O`b+!^#J?tTM1(c~{O5eRMrr=@rAm3T%}V3Wv4O{_?B9+b>utLmV;f!fCl7DwEupwHrW#!y"
    "Kk_%<W>>Y}X6H)u*Q-R8@<?lyMnk7Xf=QLUnJDG!u<HuGIQonJ7LwB&YC=`*HKAOI{uZ10N~;IYP}1N3QHp<`h}?|+Vz=O2*>ar975%i*D2~>ALLKk9s(qqT"
    "p1;(mWB2v)m5nCVSA+7l-V(@P;Xn63Ch<H?^cVdl|4jawc+g<GW0meB;$QR^{q3K;)Rw!CUTV|1f3^Az#*c`93(xyX&m*`=Nf$;djUNqbyhCNCDt@fD?P~F~"
    "VXJ`fpYflI!D%f)m3dHiE3IF+IAd17F(p04<xKxuRc}@8D&1$_ntf}`I>S12H0#*CR4ESqxl(`idU&0yd4_c#_m4-*I+dPML?`~$@}FB<UuZ*r(ci)`u3}up"
    "t`hw%HV-Jpp?lQo*!`(eeMeWIzvyq_`BLL*qvkQ1wx8<U%=!T)Wn{-UwpE%`UoCbj#lNpA`Ok5s`JzuJo_2Y}jQo|mbg5ifs|<UJ_Bk!+FZxUVnfx>HFY#|L"
    "cQifLYEr*J{EPmgzx{XoXj9Ux``5JbBi8@A!;4DK0~)22zgny`UWWgS`a=F(q_l1V|JmF1?T+8AG^0VMpInq&l%zND?)jY+o5k~Spy2$Wjy53vrGG|$Ilt&H"
    "xXlOXFZx>q9#_h%EU4G9d#2JnsJE5!&kK#pUYWT6MrTB;r^J88f5v~#54%Xajg)2o@67D{cnr`vmVNwH?)9nFJ5|O9lS=b8kE}s|u?ys%f%upBm-rVQM1P5Y"
    "f%q4^&&&qe0RP!L%vSOz7c0dJhu}YBw+I{^S=D4%51pj80000e614>Y0Jqp?SUz^7QhnzujkCX5V%GW9s_%y8_tR#zH2yPqhr^Z5@0vy(yH6_ZUUyjy`iuSo"
    "01*EY|Ds3Kmxz$s0sugNBCWKJeudKh?Z@Fid)|NkUodsQh5"
)


if __name__ == "__main__":
    main()
