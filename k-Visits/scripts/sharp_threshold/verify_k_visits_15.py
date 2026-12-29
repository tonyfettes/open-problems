#!/usr/bin/env python3
"""Replay the k = 15 certificate, including the reductions at the endpoint."""
import json
from fractions import Fraction as Q
from math import ceil
from pathlib import Path

from verify_k_visits_30 import GENERAL, check_word, classify, density, require
from verify_k_visits_below_30 import FIVE, FOUR, check_crossings, cyclic_gaps, target
from verify_k_visits_15_four import verify_minimum_four

HERE = Path(__file__).resolve().parent
DATA = Path(__file__).resolve().parents[2] / "data" / "sharp_threshold"
CAP = target(15)
CLOSED = Q(83, 96)
BOUNDS = {1: CLOSED, 4: CLOSED, 5: FIVE}


def prefixes(data):
    return {tuple(map(int, key.split(","))): record for key, record in data.items()}


def small_reductions():
    require(CAP == Q(151, 174), "15-visit endpoint")
    b = 29
    require(b >= ceil(Q(46, 2)) and Q(47, 2 * b) <= GENERAL and
            Q(1, b) - Q(1, 46) <= Q(5, 306), "exceptional cores")
    for core, word in [((2, 5, 6), "ABAC"), ((3, 3, 5), "ABC")]:
        check_word(word, core, cyclic=True)
        require(CAP - density(core) == Q(1, 870) and 46 <= 870, "three-task core")
    require((CAP - Q(2, 3)) * 4 <= GENERAL, "two threes without five")
    require((CAP - Q(1, 2)) * Q(7, 3) <= CLOSED, "two without three or five")
    check_word("ABAC", (2, 5, 7), cyclic=True)
    require(31 * (CAP - density([2, 5, 7])) <= 1, "early retirement for 2,5,7")
    require(5 * (CAP - density([2, 5])) <= CLOSED, "2,5 without 7 or 11")
    r = CAP - density([2, 5, 11])
    require(13 * r < 1, "short deadline after 2,5,11")
    for e in [14, 15]:
        check_word("ABACABAD", (2, 5, 11, e), cyclic=True)
        require(61 * (r - Q(1, e)) <= 1, "four-task tail")
    require(11 * r <= CLOSED, "multiples of eight without 23")
    r -= Q(1, 23)
    require(29 * r < 1, "short deadline after 2,5,11,23")
    for e in [30, 31]:
        check_word("ABACABADABACABAE", (2, 5, 11, 23, e), cyclic=True)
        require(76 * (r - Q(1, e)) <= 1, "five-task tail")
    require(Q(47, 2) * r <= GENERAL, "multiples of sixteen")


def sparse_tail():
    r = CAP - FIVE
    require(r == Q(1, 870), "tail budget")
    for a in range(5, 240):
        initial = 1 + ceil(a * (1 - CAP))
        first = a * max(2, 17 - initial)
        require(first <= 480 and a * r / (1 - first * r) < GENERAL, "released slots")
    q = Q(13, 12)
    require(q * CAP + q / ((q - 1) * 240) < 1, "large minimum bucket densities")


def minimum_five():
    sparse_tail()
    data = json.loads((DATA / "k_visits_15_min5.json").read_text())
    require(CAP - Q(1, 48) < FOUR, "bounded prefix potential")
    for n in range(6, 10):
        vectors = [cyclic_gaps(w, n) for w in data["cycles"][str(n)]]
        check_crossings(n, vectors, cap=CAP, threshold=FIVE, limit=48,
                        minimum=5, fix_minimum=False)

    # The two additional absorption prefixes in Arisan's Table F.2 extend the last root.
    roots = {
        (5, 5, 6, 6), (6, 6, 7, 7, 7), (6, 7, 7, 7, 7),
        (5, 6, 6, 6, 10), (5, 6, 6, 6, 11),
    }
    trees = prefixes(data["roots"])
    require(roots == trees.keys(), "absorption roots")
    for core, tree in trees.items():
        classify(prefixes(tree), cap=CAP, quota=15, bounds=BOUNDS, root=core, lower=core[-1])


if __name__ == "__main__":
    small_reductions()
    data = json.loads((DATA / "k_visits_15_min3.json").read_text())
    counts = classify(prefixes(data), cap=CAP, quota=15, bounds=BOUNDS)
    minimum_five()
    verify_minimum_four()
    print(f"Verified k = 15 at {CAP}, including {sum(counts.values())} minimum-three nodes, "
          "the bounded calendars, folded periods, absorption prefixes and unbounded tails.")
