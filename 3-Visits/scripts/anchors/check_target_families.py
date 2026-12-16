#!/usr/bin/env python3
"""Exact target times and physical rank checks, independent of the order DFS."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from random import Random


def replay(ds, starts, strict=True):
    assert len(ds) == len(starts)
    events = []
    for i, (d, x) in enumerate(zip(ds, starts, strict=True)):
        assert 1-d <= x <= d
        events.extend((x+k*d, i) for k in range(3))
    events.sort()
    if strict:
        assert all(x < y for (x, _), (y, _) in zip(events, events[1:]))
    visits = [[] for _ in ds]
    for day, (_, i) in enumerate(events, 1):
        previous = visits[i][-1] if visits[i] else 0
        assert 0 < day-previous <= ds[i], (ds, starts, visits, day, i)
        visits[i].append(day)
    assert all(len(row) == 3 for row in visits)
    return visits


def two_classes(ds):
    # Use a common denominator to leave every other lattice point empty,
    # then shift the second clock back by one tick.
    kinds = Counter(ds)
    assert len(kinds) <= 2
    m = 2
    for v in kinds.values():
        m *= v
    starts = []
    for i, (d, v) in enumerate(sorted(kinds.items())):
        starts.extend(F(j*d, v)-F(i, m) for j in range(1, v+1))
    replay(ds, starts)


def one_short(ds, sharp=False):
    n = len(ds)
    assert n >= 3 and ds[0] == n-1 and ds[1] >= n and ds[-1] >= n+2
    starts = [4-n if sharp else F(7, 2)-n]
    starts += [n-F(n-1-i, 2*n) for i in range(1, n-1)] + [n+2]
    visits = replay(ds, starts, not sharp)
    assert visits[0] == [1, 2, n+1] and visits[-1][0] == n+2


def groups(n, deficits, extras):
    r = len(deficits)
    h = sum(deficits)
    p = n-len(extras)
    assert p == r+h+1 and 2*deficits[0]+1 <= n
    assert deficits == sorted(deficits, reverse=True)
    assert extras == sorted(extras) and all(d >= n for d in extras)
    ds = [n-q for q in deficits] + [n+1]*(1+h) + extras
    labels = []
    clocks = []
    m = 1
    for i, q in enumerate(deficits):
        m += 1+q
        labels.append(m if i else m-ds[0])
        clocks.extend(m-2+F(j, 3*(q+1)) for j in range(1, q+1))
    assert m == p
    starts = labels + [n+1] + clocks
    starts.extend(p+F(1, 2)+F(j, 2*n) for j in range(1, len(extras)+1))
    replay(ds, starts)


def max_plus_one(ds, totals):
    n = len(ds)
    assert ds[-1] <= n+1
    if len(set(ds)) <= 2:
        two_classes(ds)
        totals["two clocks"] += 1
        return
    deficits = [n-d for d in ds if d < n]
    h = sum(deficits)
    extra = ds.count(n+1) - h-1
    assert extra >= 0
    groups(n, deficits, [n]*ds.count(n)+[n+1]*extra)
    totals["grouped"] += 1


def grid(n, slots, low=1, room=F(1)):
    if not slots:
        yield ()
        return
    for v in range(low, n+2):
        rest = room-F(1, v)
        if rest >= F(slots-1, n+1):
            for row in grid(n, slots-1, v, rest):
                yield (v,) + row


def main():
    parser = ArgumentParser()
    parser.add_argument("--limit", type=int, default=14)
    parser.add_argument("--trials", type=int, default=100)
    args = parser.parse_args()
    totals = Counter()
    for n in range(1, args.limit+1):
        for ds in grid(n, n):
            max_plus_one(ds, totals)
    for n in range(4, 151):
        one_short([n-1]+[n]*(n-2)+[n+2], True)
        totals["sharp"] += 1
    rng = Random(254918)
    for _ in range(args.trials):
        n = rng.randint(3, 100)
        others = sorted(rng.randint(n, 4*n) for _ in range(n-1))
        others[-1] = max(n+2, others[-1])
        one_short([n-1]+others)
        totals["one short"] += 1
        q = rng.randint(1, (n-1)//2)
        deficits = [q]
        remaining = n-q-2
        while remaining >= 3 and rng.randrange(5):
            q = rng.randint(1, min(q, (remaining-1)//2))
            deficits.append(q)
            remaining -= q+1
        extras = sorted(rng.randint(n, 4*n) for _ in range(remaining))
        groups(n, deficits, extras)
        totals["arbitrary extras"] += 1
    print(dict(sorted(totals.items())))


if __name__ == "__main__":
    main()
