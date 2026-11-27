"""Construct a 3-Visits schedule when at most one deadline is below n-1."""
import argparse
from fractions import Fraction
from itertools import combinations_with_replacement
from math import ceil

from verify_theorems import construct_3visits_dmin_n_minus_1, verify_schedule


def construct_second_minimum(deadlines):
    """Return a list of zero-based indices into the input, in visitation order."""
    if any(d < 1 for d in deadlines):
        raise ValueError("deadlines must be positive")
    if sum(Fraction(1, d) for d in deadlines) > 1:
        raise ValueError("density exceeds one")
    order = sorted(range(len(deadlines)), key=deadlines.__getitem__)
    d = [deadlines[i] for i in order]
    n = len(d)
    if not n:
        return []
    if n >= 2 and d[1] < n - 1:
        raise ValueError("the second smallest deadline must be at least n-1")
    if d[0] >= n - 1:
        word = construct_3visits_dmin_n_minus_1(d)
    else:
        word = _one_exception(d)
    return [order[i] for i in word]


def _one_exception(d):
    n = len(d)
    a = d[0]
    h = n - a
    if d[-3] >= n and d[-2] >= n + 1 and d[-1] >= n + 2:
        return [0] * 3 + list(range(1, n)) * 3

    short = [i for i in range(1, n) if d[i] == n - 1]
    neutral = [i for i in range(1, n) if d[i] == n]
    c = n - 1
    if d[-1] <= n + 1:
        donors = [i for i in range(1, c) if d[i] == n + 1]
        u = donors[:h]
        partners = donors[h:h + len(short)]
        v = neutral + donors[h + len(short):]
        assert len(u) == h and len(partners) == len(short) and v
        pairs = [i for pair in zip(partners, short) for i in pair]
        swapped = [i for pair in zip(short, partners) for i in pair]
        first = [0] + u + [0] + pairs + v
        second = [c, 0] + u + swapped + v
        third = [c] + u + swapped + v + [c]
        return first + second + third

    if d[-2] <= n:
        u = neutral[:h - 1]
        v = neutral[h - 1:]
        assert len(u) == h - 1
        first = [0] + u + [0] + short + v
        second = [0] + u + short + [c] + v
        third = u + short + [c] + v + [c]
        return first + second + third

    # All tasks except A and the two longest have deadline P = n-1.
    p = n - 1
    y = p - a + 1
    assert len(short) == p - 2 and 1 < y <= p
    x = n - 2
    holes = iter([0, 0, 0, x, c, x, x, c, c])
    word = []
    for _ in range(3):
        ordinary = iter(short)
        for pos in range(1, p + 1):
            word.append(next(holes) if pos in (1, y) else next(ordinary))
    return word + list(holes)


def check_examples():
    """Check each word independently, including the first visit and both gaps."""
    tested = 0

    def check(d):
        nonlocal tested
        verify_schedule(3, d, construct_second_minimum(d))
        tested += 1

    for d in ([], [1], [2, 2], [4, 2, 4], [60, 8, 8, 7, 3, 8, 8]):
        check(d)
    for n in range(4, 17):
        for rest in combinations_with_replacement(range(n - 1, n + 3), n - 1):
            tail_density = sum(Fraction(1, x) for x in rest)
            for a in range(2, n - 1):
                if Fraction(1, a) + tail_density <= 1:
                    check((a,) + rest)
        # Allow the longest period to grow beyond the bounded range above.
        for a in range(2, n - 1):
            for r in range(n - 2):
                base = (a,) + (n - 1,) * r + (n,) * (n - 3 - r)
                base_density = sum(Fraction(1, x) for x in base)
                for x in range(base[-1], 3 * n + 1):
                    room = 1 - base_density - Fraction(1, x)
                    if room > 0:
                        check(base + (x, max(x, ceil(1 / room))))
    print(f"Verified {tested} schedules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("deadlines", nargs="*", type=int)
    args = parser.parse_args()
    if args.deadlines:
        print(*construct_second_minimum(args.deadlines))
    else:
        check_examples()
