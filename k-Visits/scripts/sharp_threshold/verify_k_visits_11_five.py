#!/usr/bin/env python3
"""Verify the bounded and absorbing minimum-five prefixes for eleven visits."""
from fractions import Fraction
from math import ceil

from minimum_five_prefixes import load_certificate, verify_prefixes
from verify_k_visits_30 import require
from verify_k_visits_below_30 import FIVE, target

QUOTA = 11
CAP = target(QUOTA)
CLOSED = target(12)


def verify_five_prefixes():
    require(CAP == Fraction(37, 42) and CLOSED == Fraction(7, 8), "quota-eleven cap")
    require(CAP - FIVE == Fraction(1, 70), "tail at the minimum-five crossing")
    verify_prefixes(QUOTA, load_certificate(QUOTA), check_eight=check_eight_bounded)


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
