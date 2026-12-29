#!/usr/bin/env python3
"""Replay the exact thirteen-visit threshold and its endpoint classification."""
import json
from fractions import Fraction
from math import ceil
from pathlib import Path

from verify_k_visits_13_five import verify_five_prefixes
from verify_k_visits_13_four import verify_minimum_four
from verify_k_visits_13_large import verify_large
from verify_k_visits_30 import GENERAL, check_word, classify, density, require

CAP = Fraction(131, 150)
CLOSED = Fraction(73, 84)
QUOTA = 13


def check_short_cores():
    def spare(*core):
        return CAP - density(core)

    # On odd days the two finishes on day 25. Its released slots give
    # tail task j its first visit on day 26j+1, at most 27j.
    def released_odds(core, cycle):
        check_word(cycle, core, cyclic=True)
        require(cycle[::2] == "A" * (len(cycle) // 2), "odd days for the two")
        require((2 * QUOTA + 1) * spare(*core) <= 1, "released odd-day blocks")

    require(CAP - CLOSED == Fraction(3, 700), "previous closed bound")
    require(4 * spare(3, 3) < GENERAL, "two threes without five")
    check_word("ABC", (3, 3, 5), cyclic=True)
    require((3 * QUOTA + 1) * spare(3, 3, 5) <= 1, "tail after two threes and five")
    require(Fraction(7, 3) * spare(2) < CAP, "strict bound for induction on task count")
    for e in (6, 7):
        released_odds((2, 5, e), "ABAC")

    require(5 * spare(2, 5) < CLOSED, "multiples of four without eleven")
    r = spare(2, 5, 11)
    require(ceil(1 / r) == 13, "first deadline after eleven")
    require(Fraction(31, 3) * r < CLOSED, "multiples of eight from deadline 24")
    for e in range(13, 23):
        released_odds((2, 5, 11, e), "ABACABAD")

    r23 = spare(2, 5, 11, 23)
    require(ceil(1 / r23) == 26, "first deadline after 23")
    for e in range(26, 48):
        released_odds((2, 5, 11, 23, e), "ABACABADABACABAE")
    require(21 * r23 < GENERAL, "multiples of sixteen from deadline 48")

    b = 25
    require(CAP == GENERAL + Fraction(1, b) and b == 2 * QUOTA - QUOTA % 2,
            "endpoint")
    m, h = QUOTA // 2, QUOTA - QUOTA // 2
    word = "AABC" * m + "A" + "DBCED" + "BCD" * (h - 1) + "D" * (m - 1) + "E" * (QUOTA - 1)
    check_word(word, (3, 4, 4, b + 1, 2 * b), cyclic=False, quota=QUOTA)
    require(b >= ceil(Fraction(3 * QUOTA + 1, 2)) and 3 * QUOTA + 1 <= 2 * b
            and 5 * QUOTA + 1 <= 3 * b, "exceptional prefixes and their tail")
    require(b > 2 * 12 and GENERAL + Fraction(1, 24) - CAP == Fraction(1, 600),
            "closed bound and interval for twelve visits")


def check_small_minimum_tail():
    # F visits to the shortest label fit in the opening. After quota, its
    # next occurrence starts a stream with gaps at most a.
    spare = Fraction(1, 150)
    for a in range(5, 13):
        first_visits = 1 + ceil(a * (1 - CAP))
        latest = a * max(2, QUOTA + 2 - first_visits)
        require(latest <= 144, "first released core day")
    require(12 * 200 * spare / (200 - 144) < GENERAL, "all tail deadlines at least 200")
    r = spare - Fraction(1, 200)
    require(144 <= 150 and 24 <= 150 and 24 * r / (1 - 156 * r) < GENERAL,
            "alternating free days for the shortest tail task")


def check_single_three():
    data = json.loads((Path(__file__).resolve().parents[2] / "data" / "sharp_threshold" / "k_visits_13_min3.json").read_text())
    records = {tuple(map(int, key.split(","))): record for key, record in data.items()}
    counts = classify(records, cap=CAP, quota=QUOTA, bounds={1: CLOSED, 4: CAP, 5: CAP},
                      root=(3,), lower=4)
    require(sum(counts.values()) == 6778, "single-three certificate size")
    return counts


if __name__ == "__main__":
    check_short_cores()
    check_small_minimum_tail()
    verify_minimum_four()
    verify_five_prefixes()
    counts = check_single_three()
    verify_large()
    print(f"Verified k = 13 at {CAP}, including {sum(counts.values())} single-three nodes "
          "and the unique endpoint obstruction (3,4,4,25).")
