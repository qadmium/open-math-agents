"""Certified enclosure for fewest-faces-homogeneous-mono-monostatic-polyhedron (https://lefttosolve.com/physics/p/fewest-faces-homogeneous-mono-monostatic-polyhedron).

P = {x : <A_i, x> <= SCALE for every row A_i of PLANES}, all data integers. Everything below is exact integer or
rational arithmetic; no floating-point number is used. The README explains each step."""
import json
import sys
from fractions import Fraction
from itertools import combinations
from math import lcm

SCALE = 10 ** 9
PLANES = [
    (-696052822, -294390782, -644217060),
    (-776224361, -454518559, -484452366),
    (-848798405, -508730664, -317330109),
    (484386129, 22762407, -557980357),
    (767351003, 178101583, -234775683),
    (248972724, -29228692, -818729573),
    (62516642, 155989920, -832569106),
    (459081741, 425869211, -411070315),
    (550660198, 137549712, -471188303),
    (432116193, 169763021, -584671907),
    (1392902666, 8498423, 456884124),
    (557170593, 239937098, -431002903),
    (298699114, 525500109, -476742990),
    (-581510808, 187894339, -604363409),
    (-560198813, -753932023, 490298223),
    (-477184778, 382624315, -560065406),
    (798947880, -65663038, -199969264),
    (348305610, 485696520, -480786164),
    (593947170, -88946597, -424550915),
    (474063891, 261029331, -505078655),
    (-60784073, 618906790, -485478851),
    (-964068317, -455281697, 127965060),
    (242730478, 559287153, -474596081),
    (179852098, 587220358, -473953162),
    (889962959, 667365038, 473243633),
    (709921834, 820600400, 477540160),
    (-1005255602, 332190782, 313058923),
    (440006269, 969357680, 473411062),
    (-622528909, -781025810, 377447172),
    (121638585, 1044819776, 463154765),
    (321444265, 1008467248, 470574745),
    (568501056, 909542498, 476474237),
    (-258904075, 563023082, -510457057),
    (387891078, 442365996, -487546196),
    (-726586797, -703462918, 354842579),
    (-605978462, 861204941, 390088316),
    (107535279, 609270042, -474613772),
    (48401070, -420652926, -907806168),
    (25684548, 620577363, -478657259),
    (-1022023725, -244775673, 282972199),
    (-366052720, 495778685, -530722999),
    (-218623591, 1026000151, 436975329),
    (-55635996, 1048142104, 450991436),
    (-860412128, -565997594, 317511018),
    (-157155661, 601848910, -495538463),
    (-708234893, 779055835, 379276593),
    (-368440363, -984175168, 34427399),
    (-675881960, -743730922, 366626922),
    (-426643280, 959768446, 414848242),
    (81778838, -275067443, -947180073),
    (-140183182, 1038744402, 446302175),
    (28706231, 1048896687, 459648439),
    (654909928, -190283631, -315366033),
    (11495352, -549966659, -849866853),
    (644345466, -263703640, -279035237),
    (-774141834, -659907554, 343818466),
    (-271180739, -987232950, -202223456),
    (-292717033, 1005997799, 433356397),
    (-508215064, -857747891, 369418454),
    (-47039398, -712809784, -732479558),
    (-1051788350, 102704013, 297009964),
    (-898901749, -515656389, 302952453),
    (-344206991, -991133184, -24489288),
    (-985418730, 388653014, 316847830),
    (-1021653530, 275697295, 309246011),
    (214686089, 1030896671, 470133801),
    (-945364941, -487606811, -13520191),
    (-566648037, -821154064, 374002446),
    (-658580822, 820796357, 386263789),
    (-1006412295, -301209893, 278344121),
    (-835676592, 645411853, 354655867),
    (-905560271, -512514763, -159463450),
    (-987993258, -356693190, 272495143),
    (-963083985, 444631949, 317649346),
    (-796694237, 694461177, 357252804),
    (-463115139, -915744326, 262700031),
    (424257128, 365372034, -501192831),
    (-818726402, -613919738, 331702691),
    (731315202, -294282831, -132456529),
    (-152895991, -898522066, -487345965),
    (-130429602, -868796965, -540536931),
    (-934388403, -464063609, 285479596),
    (-66771798, -757134321, -688085491),
    (-935564129, 495019232, 330561065),
    (-490092304, 928428356, 409968210),
    (-223020865, -963978426, -319053811),
    (-1035920009, 219582472, 301081074),
    (-319885699, -993972770, -83695690),
    (-1045255396, 161202568, 299920483),
    (-1051247042, -72601596, 290420919),
    (-392507762, -973124965, 92811103),
    (-1054807457, 44092884, 294970976),
    (-1034348875, -187929552, 287633898),
    (-108540265, -835255684, -591877636),
    (-872131509, 595280447, 349061980),
    (-361969648, 983782208, 425808321),
    (-439916387, -938864625, 207176381),
    (-20365842, -635466098, -794979043),
    (-87297976, -797997486, -641136946),
    (-485875499, -888716015, 316800433),
    (-754119332, 736976573, 369555831),
    (-905266211, 545269071, 341065309),
    (-295494531, -992674016, -143068310),
    (-966637646, -411009787, 266173320),
    (-246999115, -977660615, -260962612),
    (-199326797, -946225476, -376245730),
    (-1054479291, -14396823, 293275592),
    (-549815295, 895501115, 401622247),
    (-175870999, -924346250, -432532782),
    (-1044127608, -130448670, 290029026),
    (-416363582, -958004326, 150483826),
]


def require(condition, message):
    if not condition:
        raise SystemExit("REJECTED: " + message)


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def sub(u, v):
    return (u[0] - v[0], u[1] - v[1], u[2] - v[2])


def enumerate_vertices(planes):
    n = len(planes)
    pair = {(i, j): cross(planes[i], planes[j]) for i, j in combinations(range(n), 2)}
    vertices = {}
    for i, j, k in combinations(range(n), 3):
        det = dot(pair[i, j], planes[k])
        if det == 0:
            continue
        sign = 1 if det > 0 else -1
        det *= sign
        point = tuple(sign * (a + b - c) for a, b, c in zip(pair[i, j], pair[j, k], pair[i, k]))
        largest = None
        for m in range(n):
            if m in (i, j, k):
                continue
            slack = det - dot(planes[m], point)
            if slack < 0:
                break
            largest = slack if largest is None else min(largest, slack)
        else:
            require(largest > 0, f"more than three planes meet at the vertex {(i, j, k)}")
            vertices[i, j, k] = tuple(Fraction(SCALE * c, det) for c in point)
    return vertices


def build_edges(vertices):
    ends = {}
    for triple in vertices:
        for facets in combinations(triple, 2):
            ends.setdefault(facets, []).append(triple)
    require(all(len(e) == 2 for e in ends.values()), "an edge does not have exactly two endpoints")
    return ends


def facet_cycle(facet, ends):
    neighbours = {}
    for facets, (a, b) in ends.items():
        if facet in facets:
            neighbours.setdefault(a, []).append(b)
            neighbours.setdefault(b, []).append(a)
    require(len(neighbours) >= 3 and all(len(x) == 2 for x in neighbours.values()), f"facet {facet} is not a polygon")
    start = min(neighbours)
    cycle, previous, current = [start], start, neighbours[start][0]
    while current != start:
        cycle.append(current)
        a, b = neighbours[current]
        previous, current = current, b if a == previous else a
    require(len(cycle) == len(neighbours), f"the boundary of facet {facet} is not one cycle")
    return cycle


def centroid(cycles, vertices):
    volume6, moment = Fraction(0), [Fraction(0)] * 3
    for cycle in cycles:
        p = vertices[cycle[0]]
        for a, b in zip(cycle[1:], cycle[2:]):
            q, r = vertices[a], vertices[b]
            d = abs(dot(p, cross(q, r)))
            require(d > 0, "a flat tetrahedron in the fan triangulation")
            volume6 += d
            for t in range(3):
                moment[t] += d * (p[t] + q[t] + r[t])
    return volume6 / 6, tuple(m / (4 * volume6) for m in moment)


def classify(values, what):
    top = max(values)
    require(top != 0, f"degenerate equilibrium at {what}")
    return top < 0


def common_denominator(point):
    h = lcm(*(c.denominator for c in point))
    return tuple(int(c * h) for c in point), h


def count_equilibria(planes, vertices, ends, g):
    n = len(planes)
    gn, gd = common_denominator(g)
    stable = []
    for i in range(n):
        square = dot(planes[i], planes[i])
        gap = SCALE * gd - dot(planes[i], gn)
        require(gap > 0, "the centroid is not an interior point")
        foot = tuple(gn[t] * square + gap * planes[i][t] for t in range(3))
        if classify([dot(planes[m], foot) - SCALE * gd * square for m in range(n) if m != i], f"facet {i}"):
            stable.append(i)
    keys = list(vertices)
    homogeneous = {v: common_denominator(vertices[v]) for v in keys}
    unstable = []
    for v in keys:
        vn, vd = homogeneous[v]
        arm = tuple(vn[t] * gd - gn[t] * vd for t in range(3))
        level = dot(arm, vn)
        if classify([dot(arm, homogeneous[w][0]) * vd - level * homogeneous[w][1] for w in keys if w != v], f"vertex {v}"):
            unstable.append(v)
    saddles = []
    for facets, (v, w) in ends.items():
        (vn, vd), (wn, wd) = homogeneous[v], homogeneous[w]
        line = tuple(wn[t] * vd - vn[t] * wd for t in range(3))
        before = dot(line, gn) * vd - dot(line, vn) * gd
        after = dot(line, wn) * gd - dot(line, gn) * wd
        require(before != 0 and after != 0, f"degenerate equilibrium at the edge {facets}")
        if before < 0 or after < 0:
            continue
        square = dot(line, line)
        s = Fraction(before, vd * gd * square)
        p = tuple(vertices[v][t] + s * line[t] for t in range(3))
        pn, pd = common_denominator(p)
        arm = tuple(pn[t] * gd - gn[t] * pd for t in range(3))
        level = dot(arm, pn)
        require(any(arm), "the centroid lies on an edge line")
        if classify([dot(arm, homogeneous[x][0]) * pd - level * homogeneous[x][1] for x in keys if x not in (v, w)], f"edge {facets}"):
            saddles.append(facets)
    return stable, unstable, saddles


def main():
    n = len(PLANES)
    require(len(set(PLANES)) == n and all(len(a) == 3 and all(type(c) is int for c in a) for a in PLANES), "bad data")
    vertices = enumerate_vertices(PLANES)
    ends = build_edges(vertices)
    require({i for triple in vertices for i in triple} == set(range(n)), "a plane does not carry a facet")
    require(len(vertices) - len(ends) + n == 2, "Euler's relation fails")
    cycles = [facet_cycle(i, ends) for i in range(n)]
    volume, g = centroid(cycles, vertices)
    stable, unstable, saddles = count_equilibria(PLANES, vertices, ends, g)
    print(f"facets {n}, edges {len(ends)}, vertices {len(vertices)}, volume {float(volume):.6f}, "
          f"centroid {[float(c) for c in g]}", file=sys.stderr)
    print(f"stable facets {stable}, unstable vertices {unstable}, saddle edges {saddles}", file=sys.stderr)
    require(len(stable) - len(saddles) + len(unstable) == 2, "the Poincare-Hopf relation fails")
    require(len(stable) == 1 and len(unstable) == 1 and not saddles, "the polyhedron is not mono-monostatic")
    return 6, n


lo, hi = main()
print(json.dumps({"interval": [str(Fraction(lo)), str(Fraction(hi))]}))