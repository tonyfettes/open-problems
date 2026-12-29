#!/usr/bin/env python3
"""Check the minimum-four branch at eleven visits."""
import json
from fractions import Fraction
from pathlib import Path

from verify_k_visits_15_four import FOUR, check_folded, check_small, power_bounds
from verify_k_visits_30 import GENERAL, require

CAP = Fraction(37, 42)
LIMIT = 47
QUOTA = 11


def verify_minimum_four():
    data = Path(__file__).resolve().parents[2] / "data" / "sharp_threshold"
    cert = json.loads((data / "k_visits_11_four.json").read_text())
    prev12 = json.loads((data / "k_visits_12_four.json").read_text())
    prev13 = json.loads((data / "k_visits_13_four.json").read_text())
    rate = CAP - FOUR
    require(rate == Fraction(13, 420), "strict residual tail budget")
    # Strict crossing gives d_j >= floor(420*j/13) + 1: 33, 65, 97, 130.
    require(4 * QUOTA + 1 <= LIMIT + 1
            and (6 + 2) * QUOTA + 1 <= 97
            and (8 + 3) * QUOTA + 1 <= 130
            and QUOTA < Fraction(1, rate), "tail block dates")
    for n in range(5, 9):
        aux = (48, 65) if n <= 6 else (48, 65, 97)
        check_small(n, cert[str(n)], cap=CAP, limit=LIMIT,
                    quota=QUOTA, auxiliary=aux)

    words = prev13["folded"] + prev12["folded"] + cert["folded"]
    bounds = [power_bounds(word, LIMIT) for word in words]
    grid = sorted({Fraction(a, 2**s) for a in range(4, LIMIT + 1) for s in range(5)
                   if Fraction(a, 2**s) >= 4})
    next_on_grid = {grid[i]: grid[i + 1] for i in range(len(grid) - 1)}
    potential_cap = CAP - Fraction(1, LIMIT)
    exceptions = tuple(tuple(Fraction(x) for x in row) for row in cert["exceptions"])
    for point in exceptions:
        require(len(point) == 9 and point[-2] == point[-1], "tightened nine-period point")
        require(not all(p.denominator == 1 for p in point), "non-integer folded point")
        smallest_folded = min(p for p in point if 2 * p >= point[-1])
        predecessor = sum(Fraction(1, p) for p in point) - Fraction(1, 2 * smallest_folded)
        require(predecessor > potential_cap, "unreachable equal ninth period")
        relaxed = point[:-1] + (next_on_grid[point[-1]],)
        require(any(all(b < 16 * p for b, p in zip(pb, relaxed)) for pb in bounds),
                "untightened ninth period")
    check_folded(words, density_cap=CAP, limit=LIMIT, exceptions=exceptions)

    # Released slots s_0 <= 44 with gaps <= 4:
    #   e (when present) takes indices 0 mod 8 (first <= 44 <= 48, gaps <= 32 <= 48);
    #   shortest tail task x >= 48 takes s_1 then indices 4 mod 8 (first <= 48, gaps <= 32);
    #   remaining tasks (all >= 65) use s_i (i >= 2, i != 0 mod 4), starting by s_2 <= 52 with gaps <= 8.
    first = 4 + 4 * (QUOTA - 2 + 1)
    origin = first + 8
    require(4 * CAP < 4 and first == 44 and first + 4 <= 48 and origin == 52
            and 8 * 4 <= 48, "four-day opening and released slot assignment")
    require(1 + (65 - origin) // 8 == 2 and 1 + (105 - origin) // 8 == 7,
            "virtual deadline cutoffs")
    require(Fraction(2 * 8 + origin - 1, 2) * (rate - Fraction(1, 105)) < GENERAL
            and Fraction(7 * 8 + origin - 1, 7) * rate < GENERAL,
            "perpetual density on the remaining slots")


if __name__ == "__main__":
    verify_minimum_four()
    print("Verified minimum four at k = 11.")
