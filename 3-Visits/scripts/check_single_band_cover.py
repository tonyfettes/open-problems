"""Decide (6) of computable_large_minimum.md for supplied open cylinders.

Run without arguments for the exact self-check. To check a cover, pass a JSON
file such as {"c":"1/2","R":"3/2","C":1,"cylinders":[{"head":[],"Z":1}]}.
A head is a list of open endpoint pairs. All ratios can be rational strings.
Exit status is zero for a cover, one for an uncovered admissible prefix.
"""

import json
import sys
from fractions import Fraction as Q
from itertools import product


def atoms(c, R, endpoints):
    """Split at endpoints, retaining each singleton and open interval."""
    cuts = sorted({c, R, Q(1)} | {x for x in endpoints if c <= x <= R})
    result = []
    for i, x in enumerate(cuts):
        if i:
            result.append((cuts[i - 1], x))
        result.append((x, x))
    return result


def representative(cell, C):
    """Return an admissible rational point of a product cell, or None."""
    if sum(lo >= 1 and hi > 1 for lo, hi in cell) > C:
        return None
    # A pair (q, True) means q plus a common positive infinitesimal.
    suffix = (Q(0), False)
    minima = []
    room = [Q(1)]
    for lo, hi in reversed(cell):
        assert hi <= 1 or lo >= 1
        lower, upper = sorted((abs(lo - 1), abs(hi - 1)))
        is_open = lo != hi
        suffix = max(suffix, (lower, is_open))
        q, strict = suffix
        if q > upper or (q == upper and (strict or is_open)):
            return None
        if q < upper:
            room.append(upper - q)
        minima.append(suffix)
    minima.reverse()
    slack = C - sum(q for q, _ in minima)
    strict_count = sum(strict for _, strict in minima)
    if slack < 0 or (slack == 0 and strict_count):
        return None
    if strict_count and slack > 0:
        room.append(slack / strict_count)
    # Replacing the infinitesimal must also preserve all strict numeric
    # inequalities between adjacent, unequal suffix minima.
    for (a, _), (b, _) in zip(minima, minima[1:]):
        if a > b:
            room.append(a - b)
    epsilon = min(room) / 2
    return tuple(
        1 + (-1 if hi <= 1 else 1) * (q + strict * epsilon)
        for (_, hi), (q, strict) in zip(cell, minima)
    )


def uncovered_prefix(c, R, C, cylinders):
    """Return None for coverage, else a prefix to be extended by ones.

    A cylinder is ([(lo, hi), ...], Z). Its final open constraint is
    1-Z < u[n+1] < 1+Z. The domain and all cylinder endpoints are rational.
    """
    c, R = Q(c), Q(R)
    if not (0 < c <= 1 <= R and isinstance(C, int) and C >= 0):
        raise ValueError("require 0 < c <= 1 <= R and a nonnegative integer C")
    boxes = []
    for head, width in cylinders:
        head = tuple((Q(lo), Q(hi)) for lo, hi in head)
        width = Q(width)
        if any(lo >= hi for lo, hi in head) or width <= 0:
            raise ValueError("open intervals and tail widths must have positive length")
        boxes.append(head + ((1 - width, 1 + width),))
    depth = max((len(box) for box in boxes), default=1)
    partition = [
        atoms(c, R, (x for box in boxes if i < len(box) for x in box[i]))
        for i in range(depth)
    ]
    # 'active' boxes satisfy all constraints tested on this cell. Once one
    # ends, it covers every extension. An admissible prefix extends by ones.
    stack = [((), boxes)]
    while stack:
        cell, active = stack.pop()
        i = len(cell)
        if any(len(box) == i for box in active):
            continue
        point = representative(cell, C)
        if point is None:
            continue
        if not active:
            return point + (Q(1),) * (depth - i)
        for part in partition[i]:
            probe = (part[0] + part[1]) / 2
            keep = [box for box in active if box[i][0] < probe < box[i][1]]
            stack.append((cell + (part,), keep))
    return None


def self_check():
    c, R = Q(1, 2), Q(3, 2)
    full = (Q(0), Q(2))
    assert uncovered_prefix(c, R, 1, [([], 1)]) is None
    assert uncovered_prefix(c, R, 1, []) is not None
    endpoint = uncovered_prefix(c, R, 1, [([], Q(1, 2))])
    assert abs(endpoint[0] - 1) == Q(1, 2)
    gap_at_one = [([(0, 1)], 2), ([(1, 2)], 2)]
    assert uncovered_prefix(c, R, 1, gap_at_one) == (1, 1)
    slow_count = [([full], Q(1, 16))]
    assert uncovered_prefix(1, Q(5, 4), 1, slow_count) is None
    assert uncovered_prefix(1, Q(5, 4), 2, slow_count) is not None
    half = Q(1, 2)
    missing_pair = [([(half, 2)], 2), ([full, (half, 2)], 2)]
    assert uncovered_prefix(half, 1, 1, missing_pair) == (half, half, 1)
    assert uncovered_prefix(half, 1, 1, missing_pair + [([full, full], 1)]) is None

    # Every cell on this quarter grid admits a sixteenth-grid witness when
    # feasible in three coordinates: positive room in the sum is at least
    # 1/4 before adding at most three strict increments of 1/16.
    partition = atoms(c, R, [Q(3, 4), Q(5, 4)])
    def owner(x):
        return next(a for a in partition if a == (x, x) or a[0] < x < a[1])
    feasible = set()
    for coords in product(range(8, 25), repeat=3):
        a, b, d = (abs(x - 16) for x in coords)
        if a >= b >= d and a + b + d <= 16 and sum(x > 16 for x in coords) <= 1:
            feasible.add(tuple(owner(Q(x, 16)) for x in coords))
    count = 0
    for cell in product(partition, repeat=3):
        point = representative(cell, 1)
        assert (point is not None) == (cell in feasible)
        if point is not None:
            assert tuple(map(owner, point)) == cell
            a, b, d = (abs(x - 1) for x in point)
            assert a >= b >= d and a + b + d <= 1 and sum(x > 1 for x in point) <= 1
        count += 1
    print(f"Verified 8 coverage cases and {count} exact product cells")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        self_check()
    elif len(sys.argv) == 2:
        with open(sys.argv[1], encoding="utf-8") as source:
            data = json.load(source, parse_float=Q)
        point = uncovered_prefix(
            data["c"], data["R"], data["C"],
            [(entry["head"], entry["Z"]) for entry in data["cylinders"]],
        )
        print("covered" if point is None else "uncovered " + " ".join(map(str, point)))
        sys.exit(point is not None)
    else:
        sys.exit("usage: check_single_band_cover.py [cover.json]")
