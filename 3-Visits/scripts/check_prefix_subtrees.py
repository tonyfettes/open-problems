"""Check minimum 4 unconditionally, or minimum 5 for a least counterexample."""

import argparse
from collections import Counter
from fractions import Fraction
from math import ceil

PINWHEEL_BOUNDS = ((1, Fraction(5, 6)), (4, Fraction(17, 20)))


def upper(shift, minimum, margin, spare):
    """Every larger next deadline allows this split."""
    if not margin > spare >= 0:
        raise ValueError("invalid density budgets")
    return max(shift + minimum - 1, ceil(shift * margin / (margin - spare)) - 1)


def horizon(prefix, spare, first_upper, minimal):
    """Upper bound on the length of any continuation with no usable split."""
    length = len(prefix)
    limit = first_upper
    while limit >= prefix[-1] and spare >= Fraction(1, limit):
        spare -= Fraction(1, limit)
        length += 1
        limit = upper(3 * length - 1, 4, Fraction(17, 20), spare)
        if minimal:
            limit = min(limit, upper(3 * length, 1, Fraction(1), spare))
    return length


def valid(deadlines, word):
    if len(word) != 3 * len(deadlines):
        return False
    counts = [0] * len(deadlines)
    last = [0] * len(deadlines)
    for day, job in enumerate(word, 1):
        if not 0 <= job < len(deadlines) or counts[job] == 3:
            return False
        if day - last[job] > deadlines[job]:
            return False
        last[job] = day
        counts[job] += 1
    return True


def find_word(deadlines, backtrack=False):
    n = len(deadlines)
    for head in range(n + 1):
        word = [i for i in range(head) for _ in range(3)] + list(range(head, n)) * 3
        if valid(deadlines, word):
            return True
    checkpoints = {j * d for j in (1, 2, 3) for d in deadlines if j * d < 3 * n}
    if any(sum(min(3, t // d) for d in deadlines) > t for t in checkpoints):
        return False

    for head in range(min(5, n) + 1):
        for tie in range(4):
            counts = [3] * head + [0] * (n - head)
            last = [0] * n
            word = [i for i in range(head) for _ in range(3)]

            def priority(i):
                rank = i if tie & 2 else -i
                remaining = (3 - counts[i]) * (n + 1)
                secondary = 5 * rank - remaining if tie & 1 else rank + remaining
                return last[i] + deadlines[i], secondary

            for t in range(3 * head + 1, 3 * n + 1):
                i = min((i for i in range(n) if counts[i] < 3), key=priority)
                if last[i] + deadlines[i] < t:
                    break
                word.append(i)
                counts[i] += 1
                last[i] = t
            if valid(deadlines, word):
                return True
    if not backtrack:
        return False

    def search(word, last, counts):
        day = len(word) + 1
        if day == 3 * n + 1:
            return valid(deadlines, word)
        active = sorted((last[i] + deadlines[i], i) for i in range(n) if counts[i] < 3)
        if any(due < day + rank for rank, (due, _) in enumerate(active)):
            return False
        for _, i in active:
            old = last[i]
            last[i] = day
            counts[i] += 1
            word.append(i)
            if search(word, last, counts):
                return True
            word.pop()
            counts[i] -= 1
            last[i] = old
        return False

    return search([], [0] * n, [0] * n)


def check(shortest, minimal):
    def new_cuts(size):
        cuts = [(3 * size - 1, minimum, bound) for minimum, bound in PINWHEEL_BOUNDS]
        if minimal:
            cuts.append((3 * size, 1, Fraction(1)))
        return cuts

    histogram = Counter()
    closed = 0

    def visit(prefix, spare, cuts):
        nonlocal closed
        n = len(prefix)
        histogram[n] += 1
        bounds = [upper(k, minimum, margin, spare)
                  for k, minimum, margin in cuts if margin > spare]
        if not bounds:
            raise ValueError(("missing finite cutoff", prefix, spare))
        top = min(bounds)
        maximum = horizon(prefix, spare, top, minimal)
        proxy = prefix + tuple(max(prefix[-1], ceil(j / spare)) for j in range(1, maximum - n + 1))
        if find_word(proxy):
            closed += 1
            return
        if not find_word(prefix, backtrack=True):
            raise ValueError(("uncovered prefix", prefix))
        if not spare:
            return
        for d in range(max(prefix[-1], ceil(1 / spare)), top + 1):
            keep = [(k, minimum, margin - Fraction(1, d - k))
                    for k, minimum, margin in cuts if d >= k + minimum]
            keep.extend(new_cuts(n + 1))
            visit(prefix + (d,), spare - Fraction(1, d), keep)

    visit((shortest,), 1 - Fraction(1, shortest), new_cuts(1))
    return dict(sorted(histogram.items())), closed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("minimum", choices=[4, 5], type=int)
    minimum = parser.parse_args().minimum
    histogram, closed = check(minimum, minimal=minimum == 5)
    if minimum == 4:
        expected = (1, 13, 101, 598, 2522, 7097, 9142, 4855, 547, 36, 16)
        expected_closed = 20622
    else:
        expected = (1, 10, 73, 439, 2381, 8947, 19190, 21577, 13641, 8765, 8398,
                    8806, 8010, 5050, 1719)
        expected_closed = 92286
    if tuple(histogram.values()) != expected or closed != expected_closed:
        raise ValueError((histogram, closed))
    print(f"Minimum {minimum}, checked {sum(histogram.values())} prefixes, closed {closed} subtrees")
