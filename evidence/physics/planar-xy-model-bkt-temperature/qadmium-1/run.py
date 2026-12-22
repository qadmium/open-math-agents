import json
import sys
from fractions import Fraction
from itertools import product

LOW = Fraction("0.485857797968")
HIGH = Fraction(5673, 5000)
TERMS = 40
GRID = 10**60
HEIGHT = 6


def bessel(order, x):
    term = Fraction(1)
    for k in range(1, order + 1):
        term *= x / (2 * k)
    total = term
    for k in range(1, TERMS + 1):
        term *= x * x / (4 * k * (k + order))
        total += term
    ratio = x * x / (4 * (TERMS + 1) * (TERMS + 1 + order))
    return total, total + term * ratio / (1 - ratio)


def outward(low, high):
    return Fraction(low.numerator * GRID // low.denominator, GRID), Fraction(
        -(-high.numerator * GRID // high.denominator), GRID
    )


def weights(beta, count):
    bottom_low, bottom_high = bessel(0, beta)
    table = [(Fraction(1), Fraction(1))]
    for n in range(1, count + 1):
        low, high = bessel(n, beta)
        table.append(outward(low / bottom_high, high / bottom_low))
    return table


def cell_weight(h, table):
    differences = sorted((abs(h[0] - h[1]), abs(h[1] - h[2]), abs(h[2] - h[0])))
    low = high = Fraction(1)
    for n in differences:
        low *= table[n][0]
        high *= table[n][1]
    return differences, low, high


def flip(h, leaves):
    return tuple(1 - x if i in leaves else x for i, x in enumerate(h))


def link_at_most_colour(h, table):
    nonpositive = [i for i in range(3) if h[i] <= 0]
    rank = (sorted(h)[1], sum(h))
    if len(nonpositive) < 2 or rank < (0, 0):
        return True
    positive = {i for i in range(3) if h[i] > 0}
    differences, _, high = cell_weight(h, table)
    allowed = 2 if rank == (0, 0) else 1
    for i in nonpositive:
        other, low, _ = cell_weight(flip(h, positive | {i}), table)
        if other != differences and high > allowed * low:
            return False
    return True


def enclosure():
    table = weights(1 / LOW, 2 * HEIGHT + 1)
    square_low, square_high = table[1][0] ** 2, table[1][1] ** 2
    print("(I_1/I_0)^2 - 1/2 at beta = 1/%s lies in [%.6e, %.6e]" % (
        float(LOW), float(square_low - Fraction(1, 2)), float(square_high - Fraction(1, 2))))
    if square_low < Fraction(1, 2):
        sys.exit("the hypothesis (I_1/I_0)^2 >= 1/2 is not verified")
    heights = range(-HEIGHT, HEIGHT + 1)
    if not all(link_at_most_colour(h, table) for h in product(heights, repeat=3)):
        sys.exit("the colour rule fails for small heights")
    print("colour rule rechecked for all %d height triples with |h| <= %d" % (len(heights) ** 3, HEIGHT))
    return LOW, HIGH


lo, hi = enclosure()
print(json.dumps({"interval": [str(lo), str(hi)]}))