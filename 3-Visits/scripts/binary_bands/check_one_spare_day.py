#!/usr/bin/env python3
"""Replay the two chains in one_spare_day.md. Run with assertions enabled."""

import argparse
import math
import random
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "calendars"))
from verify_theorems import verify_schedule


def calendar(ds, D, stats, move_last=False):
    """Nonempty short and long groups, with 2m + L = D-1."""
    a, odd = divmod(D, 2)
    n = len(ds)
    m = D-1-n
    r = a-m
    assert 0 < m < n and ds[m-1] <= a < ds[m]
    assert ds[-1] == D or (not odd and m >= 2 and ds[-1] < D)
    gaps = [a-d+odd for d in ds[:m] if a-d+odd > 0]
    s = len(gaps)
    c = list(accumulate(gaps, initial=1))
    h = [0]+[D-d for d in ds[m:n-odd]]
    assert len(h) == 2*r
    steps = [x for x in h[2::2] if x]
    p = len(steps)
    u = list(accumulate(steps, initial=c[-1]))
    assert u[-1] <= a
    stats["odd" if odd else "even"] += 1
    stats["exact short"] += not s
    stats["one long step"] += p == 1
    stats["both move"] += min(s, p) > 0
    dates = {}
    starts = (0, a, D, D+a, 2*D, 2*D+a)

    def place(i, t):
        assert 1 <= t <= 3*D and t not in dates, (i, t, ds, D)
        dates[t] = i

    def put(i, *cells):
        last = 0
        assert len(cells) == 3
        for row, col in cells:
            assert 1 <= col <= a+odd*(row % 2 == 0)
            t = starts[row-1]+col
            assert 0 < t-last <= ds[i], (i, cells, ds, D)
            place(i, t)
            last = t

    if not s and any(u[i]+h[2*i+1] > a for i in range(p+1)):
        # All the nonzero long deficits are equal here.
        b = h[1]
        assert (p+1)*b == a and h == [0]+[b]*(2*p+1)+[0]*(2*(r-1-p))
        stats["uniform"] += 1
        for j in range(3*(2*p+1)):
            place(m+j%(2*p+1), (j+1)*b)
        free = [j for j in range(1, a+1) if j % b]
        for i, col in enumerate(free[:m]):
            put(i, (1, col), (2, col), (3, col))
        for i, col in enumerate(free[m:], p+1):
            put(m+2*i-1, (1, col), (3, col), (5, col))
            put(m+2*i, (2, col), (4, col), (6, col))
        assert not move_last
        return dates

    if not s and p and steps[0] == 1:
        stats["unit helper"] += 1
        steps[0] = 2
        u = list(accumulate(steps, initial=1))
        assert u[p] <= a and u[p]+h[2*p+1] <= a
    stats["full span"] += u[-1] == a
    delta = max([0]+[u[i]+h[2*i+1]-a-odd for i in range(1, p+1)])
    v = [min(u[0]-delta, a+odd-h[1])]+[x-delta for x in u[1:]]
    assert all(x > c[-1] for x in v[1:])
    assert all(v[i]-v[i-1] >= h[2*i] for i in range(1, p+1))
    if not odd:
        assert v == u
    stats["moved first"] += v[0] != u[0]
    stats["moved pairs"] += delta > 0
    reserved = set(c+u) if s else set(u+[2])
    unused = [j for j in range(1, a+1) if j not in reserved]
    short_fixed, x_fixed = unused[:m-max(s, 1)], unused[m-max(s, 1):]
    assert len(short_fixed) == m-max(s, 1) and len(x_fixed) == r-1-p
    if s:
        assert gaps[0] <= ds[0] and 2 <= v[0] <= u[0]
        assert u[0]-v[0] <= a-h[1]
        assert all(c[j] <= ds[j-1] for j in range(2, s+1))
        second = c[:-1]
        if v[0] in second:
            j = start = second.index(v[0])
            while j < s and second[j] == v[0]+(j-start):
                second[j] += 1
                j += 1
                stats["shifted short visits"] += 1
        put(0, (1, c[0]), (1, c[1]), (2, second[0]))
        for j in range(2, s+1):
            put(j-1, (1, c[j]), (2, second[j-1]), (3, c[j-2]))
        root, bridge = c[s-1], 1
        if p:
            put(m, (2, v[0]), (3, u[0]), (3, u[p]))
        else:
            put(m, (2, v[0]), (3, root), (3, u[0]))
    else:
        root, bridge = 1, 2
        put(0, (1, 1), (1, 2), (2, 2))
        if p:
            assert steps[0] >= 2
            put(m, (2, 1), (3, 2), (3, u[p]))
        else:
            put(m, (2, 1), (3, 1), (3, 2))
    for j, col in enumerate(short_fixed, m-len(short_fixed)):
        put(j, (1, col), (2, col), (3, col))
    if odd:
        put(n-1, (2, a+1), (4, a+1), (6, a+1))
    for i in range(1, p+1):
        X, Y = m+2*i-1, m+2*i
        if i == 1:
            put(X, (1, u[i]), (3, root), (4, bridge))
            put(Y, (2, v[i]), (4, v[0]), (5, bridge))
        else:
            put(X, (1, u[i]), (3, u[i-1]), (5, u[i-2]))
            put(Y, (2, v[i]), (4, v[i-1]), (6, v[i-2]))
    for i, col in enumerate(x_fixed, p+1):
        put(m+2*i-1, (1, col), (3, col), (5, col))
    y_fixed = [j for j in range(1, a+1) if a+j not in dates]
    assert len(y_fixed) == r-1-p
    for i, col in enumerate(y_fixed, p+1):
        put(m+2*i, (2, col), (4, col), (6, col))
    if move_last:
        # Free the last occurrence of B in row three for a slower task.
        t = max(t for t, i in dates.items() if i == m)
        assert t == D+(u[p] if s or p else 2)
        del dates[t]
        place(m, D+a+v[p])
    return dates


def chains(ds, D, stats):
    dates = calendar(ds, D, stats)
    return [dates[t] for t in sorted(dates)]


def exhaustive(limit):
    stats = Counter()
    tested = equality = multi = 0
    for D in range(4, limit+1):
        a = D//2
        unit = math.lcm(*range(1, D+1))
        w = [0]+[unit//d for d in range(1, D+1)]
        for m in range(1, a):
            n = D-1-m
            ds = [D]*n

            def extend(i, low, rest):
                nonlocal tested, equality, multi
                if i == n-1:
                    word = chains(ds, D, stats)
                    verify_schedule(3, ds, word)
                    tested += 1
                    equality += rest == w[D]
                    multi += len(set(ds)) >= 4
                    return
                if i < m:
                    hi = a
                    reserve = (m-i-1)*w[a]+(n-m)*w[D]
                else:
                    low = max(a+1, low)
                    hi = D
                    reserve = (n-i-1)*w[D]
                if rest <= reserve:
                    return
                low = max(low, (unit-1)//(rest-reserve)+1)
                for d in range(low, hi+1):
                    ds[i] = d
                    extend(i+1, d, rest-w[d])

            if unit >= m*w[a]+(n-m)*w[D]:
                extend(0, 1, unit)
    print("through", limit, tested, "equality", equality,
          "four or more deadlines", multi, dict(stats), flush=True)


def seeded(trials):
    rng = random.Random(301060)
    stats = Counter()
    for _ in range(trials):
        D = rng.randint(7, 900)
        a = D//2
        m = rng.randint(1, a-1)
        ds = [a]*m+[D]*(D-1-2*m)
        room = 1-F(m, a)-F(len(ds)-m, D)
        picks = list(range(len(ds)-1))
        rng.shuffle(picks)
        for i in picks:
            if room == 0:
                break
            low = max(1 if i < m else a+1, math.ceil(1/(room+F(1, ds[i]))))
            new = rng.choice([low, max(low, ds[i]-rng.randint(0, 2)), rng.randint(low, ds[i])])
            room -= F(1, new)-F(1, ds[i])
            ds[i] = new
        ds.sort()
        assert 0 <= room == 1-sum(F(k, d) for d, k in Counter(ds).items())
        verify_schedule(3, ds, chains(ds, D, stats))
    print("seeded", trials, dict(stats), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=24)
    parser.add_argument("--trials", type=int, default=1000)
    args = parser.parse_args()
    exhaustive(args.limit)
    seeded(args.trials)
