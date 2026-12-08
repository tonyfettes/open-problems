#!/usr/bin/env python3
"""Replay the k = 30 through 33 threshold certificate using exact arithmetic."""
from collections import Counter
from fractions import Fraction
from math import ceil, gcd
from pathlib import Path
import json

GENERAL = Fraction(5, 6)
CAP = Fraction(17, 20)
QUOTA = 33
CERTIFICATE = Path(__file__).with_name("k_visits_30_certificate.json")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def density(deadlines):
    return sum((Fraction(1, d) for d in deadlines), Fraction())


def check_word(word, deadlines, *, cyclic):
    """Check initial waits, return gaps and either wraparound or exact quotas."""
    labels = [chr(ord("A") + i) for i in range(len(deadlines))]
    alphabet = set(labels)
    if cyclic:
        alphabet.add("*")
    require(set(word) <= alphabet, "unexpected letter")
    for label, deadline in zip(labels, deadlines):
        visits = [i for i, letter in enumerate(word, 1) if letter == label]
        require(visits, f"missing {label}")
        if cyclic:
            previous = visits[-1] - len(word)
        else:
            require(len(visits) == QUOTA, f"incorrect quota for {label}")
            previous = 0
        for day in visits:
            require(day - previous <= deadline, f"deadline missed for {label}")
            previous = day


def finite_leaf(core, spare, record):
    padding = record["padding"]
    check_word(record["word"], core + tuple(padding), cyclic=False)
    if spare == 0:
        require(not padding, "unexpected padding at saturation")
        return
    for rank, deadline in enumerate(padding, 1):
        require(deadline == ceil(rank / spare), "incorrect auxiliary deadline")
    h = len(padding)
    require(spare * QUOTA <= 1, "later tail blocks grow too fast")
    require((len(core) + h) * QUOTA + 1 <= ceil((h + 1) / spare),
            "first appended tail task starts too late")


def word_stream(core, word):
    check_word(word, core, cyclic=True)
    period = len(word)
    gain = word.count("*")
    prefix = [0]
    for letter in word * 2:
        prefix.append(prefix[-1] + (letter == "*"))
    windows = [min(prefix[i + r] - prefix[i] for i in range(period))
               for r in range(period)]

    def slots(deadline):
        whole, suffix = divmod(deadline, period)
        return whole * gain + windows[suffix]

    return slots, period, gain, 1, GENERAL


def filter_stream(core, record):
    active = list(core)
    period = gain = 1
    for a, m in record["filters"]:
        require(1 <= m < a and active.count(a) >= m, "unavailable filter tasks")
        for _ in range(m):
            active.remove(a)
        active = [d * (a - m) // a for d in active]
        # If the input increases by period, the previous output increases by
        # gain. Multiply period until the next floor has an integral increment.
        factor = a // gcd(a, gain * (a - m))
        period *= factor
        gain = gain * factor * (a - m) // a

    def slots(deadline):
        for a, m in record["filters"]:
            deadline = deadline * (a - m) // a
        return deadline

    minimum = record["minimum"]
    require(minimum in (1, 4) and all(d >= minimum for d in active),
            "invalid backend minimum")
    bound = CAP if minimum == 4 else GENERAL
    return slots, period, gain, minimum, bound - density(active)


def last_failure(lower, spare, stream):
    slots, period, gain, minimum, room = stream
    require(gain > 0 and gain * room > period * spare, "insufficient stream rate")
    last = lower - 1
    for first in range(lower, lower + period):
        deadline = first
        available = slots(first)
        while available < minimum or available * room < deadline * spare:
            last = max(last, deadline)
            deadline += period
            available += gain
    return last


def classify(records):
    reached = set()
    counts = Counter()

    def visit(core, lower):
        record = records[core]
        reached.add(core)
        kind = record["type"]
        counts[kind] += 1
        spare = CAP - density(core)
        require(spare >= 0, "prefix exceeds the cap")
        if kind == "finite":
            finite_leaf(core, spare, record)
            return
        require(spare > 0, "saturated prefix requires a finite witness")
        if kind == "word":
            stream = word_stream(core, record["word"])
        else:
            require(kind == "split", "unknown record type")
            stream = filter_stream(core, record)
        lower = max(lower, ceil(1 / spare))
        last = last_failure(lower, spare, stream)
        for d in range(lower, last + 1):
            # With one 3 and at most one 4, all deadlines after the second are >= 5.
            visit(core + (d,), max(5, d))

    visit((3,), 4)
    require(reached == records.keys(), "unreachable certificate record")
    return counts


def other_minima():
    require(GENERAL + Fraction(1, 60) == CAP, "cap at k=30")
    for k in range(30, QUOTA + 1):
        require(GENERAL + Fraction(1, 2 * k - k % 2) <= CAP, "cap at quota")
    require((CAP - density([2])) * Fraction(7, 3) <= GENERAL, "2 without 3 or 5")
    require(density([2, 5, 6]) > CAP, "extra deadline at most 6 after 2 and 5")
    require((CAP - density([2, 5])) * Fraction(11, 2) <= GENERAL, "2 and 5 without 7")
    check_word("ABAC", (2, 5, 7), cyclic=True)
    require((CAP - density([2, 5, 7])) * (3 * QUOTA + 1) <= 1, "2,5,7 tail")
    require(density([3, 3, 5]) > CAP, "extra short deadline after two 3s")
    require((CAP - density([3, 3])) * 4 <= GENERAL, "two 3s")


if __name__ == "__main__":
    data = json.loads(CERTIFICATE.read_text())
    records = {tuple(map(int, key.split(","))): value for key, value in data.items()}
    other_minima()
    counts = classify(records)
    print(f"Verified k = 30..33 at cap {CAP}, {sum(counts.values())} nodes: {dict(counts)}")
