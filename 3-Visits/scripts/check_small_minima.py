"""Verify the four 3-Visits words and every unpruned prefix with minimum 2 or 3."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import ceil

PINWHEEL = Fraction(5, 6)
WORDS = (
    "AAABCDBECFBDGCHIEDFGEFHIGHI",
    "AAABCDEBFGCHBDECFGDEHFGH",
    "ABCABDABCDCD",
    "AAADBCEFGBDCBEFCDGEFG",
)


def profiles():
    """Compute sufficient sorted deadlines after deleting any subset of tasks."""
    result = defaultdict(set)
    for word in WORDS:
        letters = sorted(set(word))
        if any(word.count(letter) != 3 for letter in letters):
            raise ValueError(f"invalid witness {word}")
        for size in range(1, len(letters) + 1):
            for kept in combinations(letters, size):
                last = Counter()
                largest_gap = Counter()
                day = 0
                for letter in word:
                    if letter in kept:
                        day += 1
                        largest_gap[letter] = max(largest_gap[letter], day - last[letter])
                        last[letter] = day
                result[size].add(tuple(sorted(largest_gap.values())))
    # Componentwise smaller profiles cover all instances of a larger profile.
    for size, bounds in result.items():
        minimal = []
        for candidate in sorted(bounds):
            if not any(dominates(other, candidate) for other in minimal):
                minimal.append(candidate)
        result[size] = minimal
    return result


def dominates(profile, deadlines):
    return len(profile) == len(deadlines) and all(a <= b for a, b in zip(profile, deadlines))


def exact_cuts(prefix):
    """Usable head lengths and remaining shifted-density budget for each."""
    for length in range(1, len(prefix) + 1):
        shift = 3 * length - 1
        tail = prefix[length:]
        if tail and tail[0] <= shift:
            continue
        spent = sum(Fraction(1, d - shift) for d in tail)
        yield shift, PINWHEEL - spent


def check_minimum(first, bounds):
    counts = Counter()

    def visit(prefix, density):
        size = len(prefix)
        if not any(dominates(p, prefix) for p in bounds.get(size, ())):
            raise ValueError(f"no witness for {prefix}")
        counts[size] += 1
        remaining = 1 - density
        if not remaining:
            return
        # For every viable cut with budget h > R, a next deadline D at
        # or above ceil(shift * h / (h - R)) certifies every continuation.
        # The cut immediately after the current prefix has h=5/6 > R.
        stop = min(ceil(shift * h / (h - remaining))
                   for shift, h in exact_cuts(prefix) if h > remaining)
        for deadline in range(max(prefix[-1], ceil(1 / remaining)), stop):
            visit(prefix + (deadline,), density + Fraction(1, deadline))

    visit((first,), Fraction(1, first))
    return tuple(counts[i] for i in range(1, max(counts) + 1))


if __name__ == "__main__":
    bounds = profiles()
    for minimum, expected in [
        (2, (1, 3, 5)),
        (3, (1, 7, 36, 140, 522, 1925, 6200, 12932, 3701)),
    ]:
        counts = check_minimum(minimum, bounds)
        if counts != expected:
            raise ValueError((minimum, counts, expected))
        print(f"minimum {minimum}, counts by length {counts}, total {sum(counts)}")
