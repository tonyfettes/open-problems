"""Replay the minimum-four branch for fourteen visits, using the fifteen-visit words."""
from collections import Counter
from fractions import Fraction
from math import ceil
from pathlib import Path
import json

from verify_k_visits_15_four import CAP as PREVIOUS_CAP, FOUR, LIMIT as PREVIOUS_LIMIT
from verify_k_visits_15_four import check_folded, check_small
from verify_k_visits_30 import require

CAP = Fraction(73, 84)
LIMIT = 59
QUOTA = 14
EXTRA_WORD = "AABCD" * 7 + "BCDEF" * 7 + "EFG" * 7 + "G" * 7


def truncate(word):
    count = Counter()
    retained = []
    for label in word:
        if count[label] < QUOTA:
            retained.append(label)
            count[label] += 1
    return "".join(retained)


def verify_minimum_four():
    data = json.loads((Path(__file__).resolve().parents[2] / "data" / "sharp_threshold" / "k_visits_15_four.json").read_text())
    r = CAP - FOUR
    require(r == Fraction(2, 105), "minimum-four tail density")
    require(4 * QUOTA + 1 <= LIMIT + 1 and 4 * QUOTA + 1 + QUOTA <= ceil(2 / r),
            "round-robin core and block tail")
    require(ceil(2 / r) == 105 and (8 + 2) * QUOTA + 1 <= ceil(3 / r) and QUOTA <= 1 / r,
            "auxiliary tasks and block tail")

    for n in range(5, 9):
        words = [truncate(word) for word in data[str(n)]]
        if n == 5:
            words.append(EXTRA_WORD)
        check_small(n, words, cap=CAP, limit=LIMIT, quota=QUOTA, auxiliary=(60, 105))

    require(LIMIT <= PREVIOUS_LIMIT and
            CAP - Fraction(1, LIMIT) <= PREVIOUS_CAP - Fraction(1, PREVIOUS_LIMIT),
            "bounded core within the previous folded grid and potential cap")
    check_folded(data["folded"])

    # The first four days can contain two visits to the chosen shortest task.
    require(4 * CAP < 4 and 4 + 4 * (QUOTA - 2 + 1) == 56, "first released slot")
    require(56 + 4 <= LIMIT + 1 and 52 + 16 <= ceil(2 / r), "initial dyadic slots")
    require(32 * Fraction(105, 105 - 52) * (r - Fraction(1, 150)) < 1,
            "dyadic load below the split")
    require(32 * Fraction(150, 150 - 52) * r < 1, "dyadic load above the split")


if __name__ == "__main__":
    verify_minimum_four()
    print("Verified minimum four at k = 14.")
