#!/usr/bin/env python3
"""Verify the minimum-five certificates for 14 visits."""

import json
from collections import Counter
from fractions import Fraction
from math import ceil
from pathlib import Path

from verify_k_visits_15 import HERE as PREVIOUS_DATA, prefixes
from verify_k_visits_30 import GENERAL, check_word, classify, density, require
from verify_k_visits_below_30 import FIVE, FOUR, check_crossings, cyclic_gaps, target

QUOTA = 14
CAP = target(QUOTA)
CLOSED = target(15)
ABSORPTION_ROOTS = {
    (5, 5, 6, 6), (6, 6, 7, 7, 7), (6, 7, 7, 7, 7),
    (5, 6, 6, 6, 10), (5, 6, 6, 6, 11),
}


def check_tail_estimates():
    spare = CAP - FIVE
    require(spare == Fraction(1, 420), "first-crossing tail budget")

    # log(8/7) = 2 atanh(1/15). Its first two positive terms suffice.
    q = Fraction(8, 7)
    x = (q - 1) / (q + 1)
    log_lower = 2 * (x + x**3 / 3)
    require((q - 1) * CAP + q / 122 < log_lower, "large minimum bucket rate")

    latest = 402
    for a in range(5, 122):
        mean = a * (QUOTA - a + a * CAP) + Fraction(a + 1, 2)
        require(max(2 * a, mean) <= latest, "first released occurrence")

    spacing = 121
    split = 640
    require(spacing * split * spare / (split - latest) < GENERAL,
            "tail with large first deadline")
    require(latest <= 1 / spare and 2 * spacing <= 1 / spare,
            "first task on alternating released slots")
    remainder = spare - Fraction(1, split)
    first_odd = latest + spacing
    require(first_odd * remainder < 1 and
            2 * spacing * remainder / (1 - first_odd * remainder) < GENERAL,
            "tail after its first task")


def check_bounded_prefixes(cycles, seven_task_word):
    require(CAP - Fraction(1, 48) < FOUR, "bounded prefix potential")
    seven = (6, 6, 6, 7, 7, 17, 21)
    check_word(seven_task_word, seven, cyclic=False, quota=QUOTA)
    require(QUOTA * len(seven) + 1 <= 1 / (CAP - FIVE),
            "tail after finite seven-task core")

    for n in range(6, 10):
        vectors = [cyclic_gaps(word, n) for word in cycles[str(n)]]
        if n == len(seven):
            vectors.append(seven)
        # At dimension nine, minimum 5 or 6 is in the nine-task potential lemma.
        check_crossings(n, vectors, cap=CAP, threshold=FIVE, limit=48,
                        minimum=7 if n == 9 else 5, fix_minimum=False)


def truncate(word, quota=QUOTA):
    seen = Counter()
    kept = []
    for letter in word:
        if seen[letter] < quota:
            kept.append(letter)
            seen[letter] += 1
    return "".join(kept)


def check_absorption(roots, new_words):
    bounds = dict.fromkeys((1, 4, 5), CLOSED)
    require(set(prefixes(roots)) == ABSORPTION_ROOTS, "minimum-five absorption roots")
    used = set()
    for root, records in prefixes(roots).items():
        tree = {}
        for core, record in prefixes(records).items():
            if record["type"] == "finite":
                if core in new_words:
                    word = new_words[core]
                    used.add(core)
                else:
                    word = truncate(record["word"])
                spare = CAP - density(core)
                auxiliary = len(set(word)) - len(core)
                require(auxiliary >= 0 and spare > 0, "finite absorption core")
                padding = [ceil(j / spare) for j in range(1, auxiliary + 1)]
                record = {"type": "finite", "word": word, "padding": padding}
            tree[core] = record
        classify(tree, cap=CAP, quota=QUOTA, bounds=bounds, root=root, lower=root[-1])
    require(used == set(new_words), "unused absorption words")


def verify_minimum_five():
    previous = json.loads((PREVIOUS_DATA / "k_visits_15_min5.json").read_text())
    extra = json.loads(Path(__file__).with_name("k_visits_14_min5.json").read_text())
    check_tail_estimates()
    check_bounded_prefixes(previous["cycles"], extra["seven_task_word"])
    check_absorption(previous["roots"], prefixes(extra["absorption_words"]))


if __name__ == "__main__":
    verify_minimum_five()
    print("Verified minimum five at k = 14.")
