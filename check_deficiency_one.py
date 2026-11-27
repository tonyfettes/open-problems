"""Explicit one-column theorem for d >= 5, arbitrary further deadlines."""

from fractions import Fraction
from itertools import combinations_with_replacement

from second_minimum import construct_second_minimum
from verify_theorems import verify_schedule


def construct(d, extra):
    """Return a word for [d] * (d-1) + extra, preserving the input indices."""
    if d < 5 or any(e <= 0 for e in extra):
        raise ValueError("expected d >= 5 and positive extra deadlines")
    if sum((Fraction(d, e) for e in extra), Fraction()) > 1:
        raise ValueError("density exceeds one")
    m = d - 1
    ids = sorted(range(m, m + len(extra)), key=lambda i: extra[i - m])
    k = len(ids)
    while k and extra[ids[k - 1] - m] >= 3 * (m + k) - 2:
        k -= 1
    core, tail = ids[:k], ids[k:]
    common = list(range(m))
    if k <= 2:
        labels = common + core
        deadlines = [d] * m + [extra[i - m] for i in core]
        ordered = construct_second_minimum(deadlines)
        word = [labels[i] for i in ordered]
    elif k == 3:
        order = core[::-1]
        word = [label for outlier in order for label in [outlier] + common] + order * 2
    else:
        assert k == 4 and d in (5, 6)
        word = common * 3 + core * 3
    return word + [label for label in tail for _ in range(3)]


def check():
    count = 0
    for d in range(5, 36):
        # Cover all three-job cores at full range and the two four-job cores.
        for k in ([3, 4] if d in (5, 6) else [3]):
            cap = 3 * (d - 1 + k) - 3
            floor = (d * cap + cap - (k - 1) * d - 1) // (cap - (k - 1) * d)
            for ds in combinations_with_replacement(range(floor, cap + 1), k):
                if sum(Fraction(d, e) for e in ds) > 1:
                    continue
                for extras in (ds, (10_000,) + ds[::-1] + (20_000,)):
                    if sum(Fraction(d, e) for e in extras) > 1:
                        continue
                    verify_schedule(3, [d] * (d - 1) + list(extras), construct(d, extras))
                    count += 1
        for ds in ([], [d], [2 * d, 2 * d], [1000 * d] * 80):
            verify_schedule(3, [d] * (d - 1) + ds, construct(d, ds))
            count += 1
    print(f"Replayed {count} schedules for the one-column theorem")


if __name__ == "__main__":
    check()
