#!/usr/bin/env python3
"""Exact threshold with one deadline above n, checked by daily recursion."""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement


def threshold(n, q):
    """q contains the strictly positive deficits in nonincreasing order."""
    if not q:
        return n
    if 2*q[0] > n:
        return None
    if all(s+h < n for i, (s, h) in enumerate(zip(accumulate(q), q)) if i):
        return n+1+sum(q)
    if q[0] == q[-1] and (len(q)+1)*q[0] == n:
        return 3*(n-q[0])+1
    return None


def construct(n, q):
    """Build the three rows at the threshold, with zero-based labels."""
    assert q and threshold(n, q) is not None
    r, c = len(q), n-1
    if r >= 2 and (r+1)*q[0] == n and q[0] == q[-1]:
        orders = ([r-1, *range(r)], [*range(r), 0], [*range(1, r-1), c, c, c])
    else:
        orders = ([0, *range(r)], [*range(r), c], [*range(1, r), c, c])
    cols = list(accumulate(q, initial=0))
    word = []
    for order in orders:
        slots = dict(zip(cols, order, strict=True))
        neutral = iter(range(r, c))
        word.extend(slots[j] if j in slots else next(neutral) for j in range(n))
    return word


def audit(word, ds):
    assert len(word) == 3*len(ds)
    last, counts = [0]*len(ds), [0]*len(ds)
    for t, i in enumerate(word, 1):
        assert 0 <= i < len(ds) and t-last[i] <= ds[i]
        last[i] = t
        counts[i] += 1
    assert all(x == 3 for x in counts)


@lru_cache(maxsize=500_000)
def possible(state):
    """Each job has its current remaining time followed by the later gap caps."""
    if not state:
        return True
    # Even if no visit is early, the cumulative caps are upper bounds.
    due = sorted(time for job in state for time in accumulate(job))
    if any(x < i for i, x in enumerate(due, 1)):
        return False
    for i, job in enumerate(state):
        if i and job == state[i-1]:
            continue
        if state[0][0] == 1 and job[0] > 1:
            break
        left = [(other[0]-1, *other[1:]) for other in state[:i]+state[i+1:]]
        if len(job) > 1:
            left.append(job[1:])
        if possible(tuple(sorted(left))):
            return True
    return False


def check(limit):
    events = Counter()
    for n in range(2, limit+1):
        for ds in combinations_with_replacement(range(1, n+1), n-1):
            q = tuple(n-d for d in ds if d < n)
            if not q:
                continue
            m = threshold(n, q)
            if m is not None:
                audit(construct(n, q), ds+(m,))
                events["third-row start" if m > 2*n else "second-row start"] += 1
            # No first visit can be later than 3n-2 in a compact schedule.
            for bound in ([m-1, m] if m is not None else [3*n-2]):
                got = possible(tuple((d, d, d) for d in ds+(bound,)))
                assert got == (m is not None and m <= bound), (ds, bound, got, m)
                events["positive" if got else "negative"] += 1
        possible.cache_clear()
    ds = (3, 4, 5, 5)
    assert possible(tuple((d, d, d) for d in ds))
    assert not possible(tuple((d, d-1, d+1) for d in ds))
    return events


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=8)
    args = parser.parse_args()
    print(dict(sorted(check(args.limit).items())))


if __name__ == "__main__":
    main()
