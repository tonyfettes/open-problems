"""Exhaust the minimum-four cases for thirteen visits."""
from fractions import Fraction
from math import ceil
from pathlib import Path
import json

from verify_k_visits_15_four import FOUR, check_folded, check_small, power_bounds
from verify_k_visits_30 import require

CAP = Fraction(131, 150)
PREVIOUS = Fraction(73, 84)
LIMIT = 55
QUOTA = 13


def verify_minimum_four():
    data = json.loads((Path(__file__).resolve().parents[2] / "data" / "sharp_threshold" / "k_visits_13_four.json").read_text())
    r = CAP - FOUR
    require(r == Fraction(7, 300) and QUOTA < 1 / r, "minimum-four tail budget")
    require(4 * QUOTA + 1 <= LIMIT + 1 and 5 * QUOTA + 1 <= ceil(2 / r),
            "round-robin core and block tail")
    for n in range(5, 9):
        h = 2 if n < 8 else 3
        auxiliary = (LIMIT + 1,) + tuple(ceil(j / r) for j in range(2, h + 1))
        require((n + h) * QUOTA + 1 <= ceil((h + 1) / r), "first later block")
        check_small(n, data[str(n)], cap=CAP, limit=LIMIT, quota=QUOTA, auxiliary=auxiliary)

    # For this one tightened box, increasing the last entry by one grid step suffices.
    point = (4, 9, Fraction(21, 2), 11, 13, 13, 13, 13, 13)
    grid = {Fraction(a, 2**s) for a in range(4, LIMIT + 1) for s in range(5)}
    next_period = min(p for p in grid if p > point[-1])
    relaxed = point[:-1] + (next_period,)
    require(any(all(bound < 16 * p for bound, p in zip(power_bounds(w, LIMIT), relaxed))
                for w in data["folded"]), "untightened ninth period")
    # The nonintegral point itself would have to be the result of a last fold.
    density = sum(Fraction(1, p) for p in point)
    require(any(Fraction(p).denominator > 1 for p in point), "a fold is necessary")
    for i, p in enumerate(point):
        if 2 * p >= max(point[:i] + point[i + 1:]):
            require(density - Fraction(1, 2 * p) > CAP - Fraction(1, LIMIT),
                    "potential of the predecessor of the exceptional point")
    check_folded(data["folded"], density_cap=CAP, limit=LIMIT, exceptions=(point,))

    first = 4 + 4 * (QUOTA - 2 + 1)
    require(4 * CAP < 4 and first == 52 and first + 4 <= LIMIT + 1,
            "first released slots")
    origin = first + 12
    def virtual(d):
        return 1 + (d - origin) // 16
    require(ceil(2 / r) == 86 and virtual(86) == 2 and virtual(120) == 4,
            "first virtual tail deadlines")
    # For virtual deadline f the largest d is 16*f + origin - 1.
    require(Fraction(2 * 16 + origin - 1, 2) * (r - Fraction(1, 120)) <= PREVIOUS and
            Fraction(4 * 16 + origin - 1, 4) * r <= PREVIOUS,
            "transformed finite tail density")


if __name__ == "__main__":
    verify_minimum_four()
    print("Verified minimum four at k = 13.")
