#!/usr/bin/env python3
"""Verify the bounded and absorbing minimum-five prefixes for eleven visits."""
import json
from fractions import Fraction
from math import ceil
from pathlib import Path

from verify_k_visits_14_five import ABSORPTION_ROOTS
from verify_k_visits_15 import HERE as PREVIOUS_DATA, prefixes
from verify_k_visits_30 import classify, require
from verify_k_visits_below_30 import FIVE, FOUR, check_crossings, cyclic_gaps, target

QUOTA = 11
CAP = target(QUOTA)
CLOSED = target(12)


def verify_five_prefixes():
    data = json.loads(Path(__file__).with_name("k_visits_11_min5.json").read_text())
    periodic = json.loads((PREVIOUS_DATA / "k_visits_15_min5.json").read_text())
    require(CAP == Fraction(37, 42) and CLOSED == Fraction(7, 8), "quota-eleven cap")
    require(CAP - Fraction(1, 28) < FOUR, "bounded prefix potential")
    require(CAP - FIVE == Fraction(1, 70), "tail at the minimum-five crossing")
    for n in range(6, 10):
        words = periodic["cycles"][str(n)] + data["cycles"].get(str(n), [])
        vectors = [cyclic_gaps(word, n) for word in words]
        check_crossings(n, vectors, cap=CAP, threshold=FIVE, limit=28,
                        minimum=7 if n == 9 else 5, fix_minimum=False)
        if n == 8:
            check_eight_bounded(vectors, cap=CAP, threshold=FIVE, limit=83)
    roots = prefixes(data["roots"])
    require(roots.keys() == ABSORPTION_ROOTS, "minimum-five absorption roots")
    bounds = dict.fromkeys((1, 4, 5), CLOSED)
    for root, tree in roots.items():
        classify(prefixes(tree), cap=CAP, quota=QUOTA, bounds=bounds,
                 root=root, lower=root[-1])


def check_eight_bounded(vectors, *, cap, threshold, limit):
    """Cover every 8-task instance in [7, limit] with minimum 7 and density in (threshold, cap]."""
    allowed = [[0] * (limit + 1) for _ in range(8)]
    for i, gaps in enumerate(vectors):
        for j, gap in enumerate(gaps):
            for d in range(gap, limit + 1):
                allowed[j][d] |= 1 << i

    def visit(pos, prev, used, candidates):
        left = 8 - pos
        if used + Fraction(left, limit) > cap or used + Fraction(left, prev) <= threshold:
            return
        if not left:
            require(candidates, "uncovered eight-task bounded instance")
            return
        bounds = [max(prev, ceil(j / (cap - used - Fraction(left - j, limit))))
                  for j in range(1, left + 1)]
        if bounds[-1] > limit:
            return
        common = candidates
        for idx, lower in enumerate(bounds, pos):
            common &= allowed[idx][lower]
        if common:
            return
        upper = limit if used >= threshold else min(limit, ceil(left / (threshold - used)) - 1)
        for d in range(bounds[0], upper + 1):
            visit(pos + 1, d, used + Fraction(1, d), candidates & allowed[pos][d])

    visit(1, 7, Fraction(1, 7), allowed[0][7])


if __name__ == "__main__":
    verify_five_prefixes()
    print("Verified bounded and absorbing minimum-five prefixes at k = 11.")
