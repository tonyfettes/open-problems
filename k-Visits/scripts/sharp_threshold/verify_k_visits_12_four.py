"""Check the minimum-four branch at twelve visits."""
from fractions import Fraction
from pathlib import Path
import json

from verify_k_visits_15_four import FOUR, check_folded, check_small, power_bounds
from verify_k_visits_30 import require

CAP = Fraction(7, 8)
LIMIT = 51
QUOTA = 12


def verify_minimum_four():
    data = Path(__file__).resolve().parents[2] / "data" / "sharp_threshold"
    cert = json.loads((data / "k_visits_12_four.json").read_text())
    previous = json.loads((data / "k_visits_13_four.json").read_text())
    rate = CAP - FOUR
    require(rate == Fraction(1, 40), "strict residual tail budget")
    # A strict inequality gives d_j >= 40*j+1.
    require(4 * QUOTA + 1 <= LIMIT + 1 and 5 * QUOTA + 1 <= 81
            and (8 + 2) * QUOTA + 1 <= 121 and QUOTA <= 40, "tail block dates")
    for n in range(5, 9):
        check_small(n, cert[str(n)], cap=CAP, limit=LIMIT,
                    quota=QUOTA, auxiliary=(52, 81))

    words = previous["folded"] + cert["folded"]
    point = (4, 9, Fraction(21, 2), 11, 13, 13, 13, 13, 13)
    grid = {Fraction(a, 2**s) for a in range(4, LIMIT + 1) for s in range(5)}
    next_period = min(p for p in grid if p > point[-1])
    relaxed = point[:-1] + (next_period,)
    require(any(all(bound < 16 * p for bound, p in zip(power_bounds(word, LIMIT), relaxed))
                for word in words), "untightened ninth period")
    predecessor = sum(Fraction(1, p) for p in point) - Fraction(1, 18)
    require(next_period == Fraction(27, 2) and predecessor > CAP - Fraction(1, LIMIT),
            "unreachable last fold")
    check_folded(words, density_cap=CAP, limit=LIMIT, exceptions=(point,))

    first = 4 + 4 * (QUOTA - 2 + 1)
    origin = first + 12
    require(4 * CAP < 4 and first == 48 and first + 4 <= 52 and origin == 60,
            "four-day opening and first released slots")
    require(1 + (81 - origin) // 16 == 2 and 1 + (120 - origin) // 16 == 4,
            "virtual deadline cutoffs")
    require(Fraction(2 * 16 + origin - 1, 2) * (rate - Fraction(1, 120)) <= Fraction(5, 6)
            and Fraction(4 * 16 + origin - 1, 4) * rate <= Fraction(5, 6),
            "perpetual density on the remaining slots")


if __name__ == "__main__":
    verify_minimum_four()
    print("Verified minimum four at k = 12.")
