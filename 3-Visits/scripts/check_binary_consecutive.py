"""Construct finite schedules with a single short period and two adjacent long periods."""

from math import lcm
from random import Random

from check_upper_deadline import two_period_word
from second_minimum import construct_second_minimum


def phase_word(g, m, ds):
    """A uniform calendar for the short group, followed by daily long visits."""
    c, r = len(ds), g - m
    base, rem = divmod(c * g, r)
    assert c <= 3 * r <= 2 * c and 2 * c + 3 * m <= 2 * base
    for phase in range(r):
        first_cycle = [1 + (k * g + phase) // r for k in range(r)]
        long_days = [j * g + t for j in range(3) for t in first_cycle]
        long_days.extend(range(3 * g + 1, 3 * m + 3 * c + 1))
        tight = [max(long_days[i], long_days[i + c] - long_days[i],
                     long_days[i + 2 * c] - long_days[i + c]) for i in range(c)]
        assert max(tight) <= base + int(rem != 0)
        if sum(d > base for d in tight) > sum(d > base for d in ds):
            continue
        order = [None] * c
        for pos, task in zip(sorted(range(c), key=tight.__getitem__),
                             sorted(range(c), key=ds.__getitem__)):
            assert tight[pos] <= ds[task]
            order[pos] = m + task
        short_days = sorted(set(range(1, g + 1)) - set(first_cycle))
        short_at = {j * g + t: i for j in range(3) for i, t in enumerate(short_days)}
        long_iter = iter(order * 3)
        return [short_at[t] if t in short_at else next(long_iter)
                for t in range(1, 3 * m + 3 * c + 1)]
    raise AssertionError("no phase passed")


def construct(g, m, long_deadlines):
    """IDs index m identical short tasks followed by the original long list."""
    ds = list(long_deadlines)
    if g < 1 or m < 0 or any(d <= g for d in ds):
        raise ValueError("invalid short or long periods")
    c, r = len(ds), g - m
    scale = lcm(g, *set(ds))
    if m * (scale // g) + sum(scale // d for d in ds) > scale:
        raise ValueError("density exceeds one")
    if not ds:
        return list(range(m)) * 3
    b = min(ds)
    if c * g <= b * r:
        return two_period_word([g] * m + [b] * c)
    if m == 0 and max(ds) <= b + 1:
        return two_period_word(ds)
    if m == 1 and min(ds) >= c:
        return construct_second_minimum([g] + ds)
    base, rem = divmod(c * g, r)
    if c >= 3 * r and b >= base:
        return list(range(m)) * 3 + list(range(m, m + c)) * 3
    if (c <= 3 * r <= 2 * c and 2 * c + 3 * m <= 2 * base and b >= base
            and (not rem or sum(d > base for d in ds) >= c * rem // r + 1)):
        return phase_word(g, m, ds)
    raise ValueError("outside the sufficient conditions")


def verify(g, m, ds):
    hits = [[] for _ in range(m + len(ds))]
    word = construct(g, m, ds)
    for day, t in enumerate(word, 1):
        hits[t].append(day)
    for d, visits in zip([g] * m + ds, hits):
        assert len(visits) == 3
        i, j, k = visits
        assert max(i, j - i, k - j) <= d


def check():
    rng = Random(7123)
    checked = added = 0
    for g in range(1, 26):
        for m in range(g):
            r = g - m
            for b in range((7 * g + 3) // 4, 3 * g + 3):
                for c in range(b * r // g + 1, (b + 1) * r // g + 1):
                    for p in range(c + 1):
                        if (c * (b + 1) - p) * g > r * b * (b + 1):
                            continue
                        ds = [b] * (c - p) + [b + 1] * p
                        rng.shuffle(ds)
                        verify(g, m, ds)
                        checked += 1
                        if p and m:
                            ds[ds.index(b + 1)] += 5 * g
                            # The two-class density test may become applicable after the raise.
                            verify(g, m, ds)
                            added += 1
    print("Adjacent profiles above homogeneous capacity, g=1..25:", checked)
    print("Variants with an increased long deadline:", added)


if __name__ == "__main__":
    check()
