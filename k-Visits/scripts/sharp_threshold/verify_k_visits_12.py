#!/usr/bin/env python3
"""Replay the twelve-visit threshold and its unique endpoint obstruction."""
import json
from fractions import Fraction
from math import ceil
from pathlib import Path

from verify_k_visits_12_five import verify_five_prefixes
from verify_k_visits_12_four import verify_minimum_four
from verify_k_visits_12_mid import verify_bounded_minimum
from verify_k_visits_12_three import check_single_three

from verify_k_visits_30 import GENERAL, check_word, density, require

CAP = Fraction(7, 8)
CLOSED = Fraction(131, 150)
QUOTA = 12


def check_short_cores():
    def spare(*core):
        return CAP - density(core)

    def released_odds(core, cycle):
        check_word(cycle, core, cyclic=True)
        require(cycle[::2] == "A" * (len(cycle) // 2), "odd days for the two")
        require((2 * QUOTA + 1) * spare(*core) <= 1, "released odd-day blocks")

    require(CAP - CLOSED == Fraction(1, 600), "previous closed bound")
    require(4 * spare(3, 3) == GENERAL, "perpetual bound after two threes")
    check_word("ABC", (3, 3, 5), cyclic=True)
    require((3 * QUOTA + 1) * spare(3, 3, 5) <= 1, "tail after two threes and five")

    # Beyond the listed small range d / floor(d/b) decreases block by block.
    require(Fraction(7, 3) * spare(2) == CAP, "even-day conversion")
    require([d for d in (4, 6, 7) if 3 * d == 7 * (d // 2)] == [7]
            and Fraction(9, 4) < Fraction(7, 3) and (7 * spare(2)).denominator != 1,
            "strict even-day density for integer multisets")
    for e in (6, 7):
        released_odds((2, 5, e), "ABAC")

    require(5 * spare(2, 5) == CAP, "multiples of four")
    require([d for d in range(8, 16) if d != 11 and d == 5 * (d // 4)] == [10, 15]
            and Fraction(19, 4) < 5 and (30 * spare(2, 5)).denominator != 1,
            "strict density on multiples of four for integer multisets")
    r = spare(2, 5, 11)
    require(ceil(1 / r) == 12, "first deadline after eleven")
    require(Fraction(31, 3) * r < CLOSED, "multiples of eight from deadline 24")
    for e in range(12, 23):
        released_odds((2, 5, 11, e), "ABACABAD")

    r23 = spare(2, 5, 11, 23)
    require(ceil(1 / r23) == 25, "first deadline after 23")
    for e in range(25, 48):
        released_odds((2, 5, 11, 23, e), "ABACABADABACABAE")
    require(21 * r23 < CLOSED, "multiples of sixteen from deadline 48")

    b = 24
    require(CAP == GENERAL + Fraction(1, b) and b == 2 * QUOTA, "endpoint")
    m, h = QUOTA // 2, QUOTA - QUOTA // 2
    word = "ABCA" * m + "DBCED" + "BCD" * (h - 1) + "D" * (m - 1) + "E" * (QUOTA - 1)
    check_word(word, (3, 4, 4, b + 1, 2 * b), cyclic=False, quota=QUOTA)
    require(b >= ceil(Fraction(3 * QUOTA + 1, 2)) and 3 * QUOTA + 1 <= 2 * b
            and 5 * QUOTA + 1 <= 3 * b, "exceptional prefixes and their tail")
    require(b > 2 * 11 - 1 and GENERAL + Fraction(1, 21) - CAP == Fraction(1, 168),
            "closed bound and interval for eleven visits")


def check_medium_tail():
    spare = CAP - Fraction(13, 15)
    require(spare == Fraction(1, 120), "tail at the minimum-five crossing")
    for a in range(5, 13):
        opening = 1 + ceil(a * (1 - CAP))
        first = a * max(2, QUOTA + 2 - opening)
        require(first <= (110 if a <= 10 else 132), "first released date")

    require(12 * 180 * spare / (180 - 132) == Fraction(3, 8) < GENERAL,
            "all tail deadlines at least 180")
    rest = spare - Fraction(1, 180)
    require(24 <= 120 and 24 * rest / (1 - 144 * rest) == Fraction(1, 9) < GENERAL,
            "alternate dates after serving the shortest tail task")
    rest = spare - Fraction(1, 132)
    require(rest == Fraction(1, 1320) and 12 * rest / (1 - 132 * rest) == Fraction(1, 99) < GENERAL,
            "remaining tail after the bounded periodic core")


def verify_large_minimum():
    cap = CAP
    spare = CAP - CLOSED
    require(cap == Fraction(7, 8) and spare == Fraction(1, 600),
            "potential crossing at the thirteen-visit bound")
    q = Fraction(8, 7)
    x = (q - 1) / (q + 1)
    require((q - 1) * cap + q / 135 < 2 * (x + x**3 / 3), "bucket rate")
    for a in range(13, 135):
        released = a * (12 - a + a * cap) + Fraction(a + 1, 2)
        require(max(2 * a, released) <= 313, "first released date")
    require(134 <= 313 < 1 / spare and 134 * spare / (1 - 313 * spare) < GENERAL,
            "sparse tail on the released stream")


if __name__ == "__main__":
    check_short_cores()
    check_medium_tail()
    verify_large_minimum()
    verify_minimum_four()
    verify_five_prefixes()
    data = Path(__file__).resolve().parents[2] / "data" / "sharp_threshold"
    base = json.loads((data / "k_visits_13_min3.json").read_text())
    corrections = json.loads((data / "k_visits_12_min3_delta.json").read_text())
    counts = check_single_three(base, corrections)
    require(sum(counts.values()) == 5954, "single-three certificate size")
    verify_bounded_minimum()
    print(f"Verified k = 12 at {CAP}, including {sum(counts.values())} single-three nodes "
          "and the unique endpoint obstruction (3,4,4,24).")
