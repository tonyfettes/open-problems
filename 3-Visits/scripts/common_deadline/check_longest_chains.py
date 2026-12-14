#!/usr/bin/env python3
"""Construct and replay sparse calendars from longest_chains.md."""

import argparse
from collections import Counter
from fractions import Fraction as F
from random import Random


def exact_groups(D, fast, middle, reserve, record):
    if not fast or not middle:
        for i, d in enumerate(fast+middle, 1):
            reserve(*range(i, D+1, d))
            record(d, i, i+d, i+2*d)
        return
    assert D % 6 == 0
    g = D//6
    f, m = len(fast), len(middle)
    col = 0

    def put(d, *rows):
        visits = [(row-1)*g+col for row in rows]
        reserve(*(t for t in visits if t <= D))
        record(d, *visits)

    for _ in range(f//2):
        col += 1
        put(2*g, 1, 3, 5)
        put(2*g, 2, 4, 6)
    if f % 2:
        col += 1
        put(2*g, 1, 3, 5)
        if m % 3:
            put(3*g, 2, 4, 7)
            m -= 1
    for i in range(m):
        if i % 3 == 0:
            col += 1
        j = 1+i%3
        put(3*g, j, j+3, j+6)
    assert col <= g


def construct(D, r, ds, stats):
    """Reserve at most r columns mod D for the sorted list ds of shorter periods."""
    assert 0 < r < D and tuple(sorted(ds)) == ds
    assert all(0 < d < D for d in ds)
    assert sum(F(D, d) for d in ds) <= r
    fast = [d for d in ds if 3*d <= D]
    middle = [d for d in ds if 2*d <= D < 3*d]
    long = [d for d in ds if 2*d > D]
    s = r-3*len(fast)-2*len(middle)-len(long)
    assert 0 <= s and D >= 1000*r*s
    used = set()
    jobs = []

    def record(d, x, y, z):
        jobs.append((d, (x, y, z)))

    def reserve(*cols):
        for col in cols:
            assert 1 <= col <= D and col not in used
            used.add(col)
        assert len(used) <= r

    def free(x):
        while x in used:
            x += 1
        return x

    def retire(dates):
        for i, d in enumerate(dates):
            record(d, 3*i+1, 3*i+2, 3*i+3)

    def opposite(dates):
        # Two columns with gaps floor(D/2) and ceil(D/2).
        x = 1
        for d in dates:
            while x in used or x+D//2 in used:
                x += 1
            reserve(x, x+D//2)
            record(d, x, x+D//2, D+x)

    def chain1(y, group):
        # Each job returns to the preceding column. The first third visit
        # uses the final column of the chain in row two.
        col = [y]
        for d in group:
            x = free(col[-1]+D-d)
            reserve(x)
            col.append(x)
        for i, d in enumerate(group):
            last = 2*D+col[i-1] if i else D+col[-1]
            record(d, col[i+1], D+col[i], last)

    def chain2(y, group):
        for d in group:
            z = free(D+y-d)
            reserve(z)
            x = free(z-d)
            reserve(x)
            record(d, x, z, D+y)
            y = x

    def single_spare():
        # The exact-pair construction for n+1, including its cyclic case.
        col = [1]
        for d in ds:
            col.append(col[-1]+D-d)
        if col[-1] > ds[-1]:
            stats["one spare cycle"] += 1
            g = D-ds[0]
            assert ds == (D-g,)*len(ds) and (len(ds)+1)*g == D
            reserve(*range(g, D+1, g))
            for i, d in enumerate(ds, 1):
                record(d, i*g, D+(i-1)*g, D+len(ds)*g if i == 1 else 2*D+(i-2)*g)
        else:
            stats["one spare path"] += 1
            reserve(*col)
            for i, d in enumerate(ds):
                record(d, col[i+1], D+col[i], 1 if not i else 2*D+col[i-1])

    def bins2(group):
        bins = []
        load = F(0)
        for d in group:
            cost = F(D, d)-2
            if not bins or load+cost > 1-F(9*r, D):
                bins.append([])
                load = F(0)
            load += cost
            assert load <= 1-F(9*r, D)
            bins[-1].append(d)
        return bins

    def bins1(group):
        bins = []
        load = 0
        for d in group:
            g = D-d
            if not bins or load+g > D-3*r:
                bins.append([])
                load = g
            load += g
            assert load <= D-3*r
            bins[-1].append(d)
        return bins

    def odd_case(t, group):
        stats["odd repair"] += 1
        a, b, c = group[:3]
        p = D//5
        x = p+D-b
        u = 1+D-c
        reserve(p, p+a, x, u)
        record(a, p, p+a, D+u)
        record(b, x, D+p, D+p+a)
        record(c, u, D+1, D+x)
        rest = group[3:3*t+2]
        tail = group[3*t+2:]
        assert len(rest) == 3*t-1 and t >= 1
        for j, d in enumerate(rest, 2):
            chain1(j, [d]+(tail if j == 2 else []))

    if not s:
        stats["exact"] += 1
        assert not long and all(3*d == D for d in fast)
        assert all(2*d == D for d in middle)
        exact_groups(D, fast, middle, reserve, record)
        return jobs, used

    near = [d for d in long if 2*d-D < 3*r]
    long = long[len(near):]
    n = len(near)
    assert n <= s
    e = int(n > 0)
    S = s-n+e
    f, b = len(fast), len(middle)
    stats["near"] += e

    if S == 1 and not f and not b:
        if not e:
            single_spare()
        else:
            stats["half source"] += 1
            y = 1+D//2
            reserve(1, y)
            record(near[0], 1, y, D+1)
            chain1(y, long)
            opposite(near[1:])
        return jobs, used

    a = min(b, S)
    t = min(len(long), (S-a)//2)
    idle = S-a-2*t
    H = 3*(f+a+t)+idle
    reserve(*range(1, H+1))
    retire(fast+middle[:a]+long[:t])
    if e:
        x = D-near[0]+1
        reserve(x)
        record(near[0], x, D+1, D+x)
    two = bins2(middle[a:])
    one = bins1(long[t:])
    if len(two)+len(one) > H-e:
        assert not (f or b or e) and idle == 1 and t >= 1
        assert S == 2*t+1
        used.remove(H)  # The extra first-row position moves to the special triple.
        odd_case(t, long[t:])
    else:
        stats["ordinary"] += 1
        stats["both chains"] += bool(two and one)
        y = e+1
        for group in two:
            chain2(y, group)
            y += 1
        for group in one:
            chain1(y, group)
            y += 1
    opposite(near[e:])
    return jobs, used


def replay(D, r, ds, stats):
    try:
        jobs, columns = construct(D, r, ds, stats)
        assert sorted(d for d, _ in jobs) == list(ds)
        assert len(columns) <= r
        dates = set()
        for d, visit in jobs:
            assert len(visit) == 3
            last = 0
            for t in sorted(visit):
                assert t not in dates and 0 < t-last <= d, (d, visit)
                assert (t-1) % D+1 in columns
                dates.add(t)
                last = t
    except Exception:
        print("failed D, r, ds", D, r, ds)
        raise
    stats["calendars"] += 1


def trials(count, rng, stats):
    for index in range(count):
        f = rng.randrange(6)
        b = rng.randrange(20)
        n = rng.randrange(1, 30)
        s = rng.randint(1, 16)
        if index % 4 == 0:
            f = b = 0
        if index % 4 == 1:
            f = 0
            b = rng.randrange(1, s+1)
        r = 3*f+2*b+n+s
        D = 1000*r*s+rng.randrange(1000)
        if D%3 and f:
            D += 3-D%3
        if D%2 and b:
            D += 3
        ds = [D//3]*f+[D//2]*b+[D-1]*n
        left = r-sum(F(D,d) for d in ds)
        for j in rng.sample(range(len(ds)), len(ds)):
            old = ds[j]
            room = left+F(D, old)
            lo = (D*room.denominator+room.numerator-1)//room.numerator
            if j >= f+b:
                lo = max(lo, D//2+1)
            elif j >= f:
                lo = max(lo, D//3+1)
            d = min(old, rng.choice((lo, old, rng.randint(lo, old),
                                     max(lo,D//2+rng.randint(1,2*r)))))
            left = room-F(D,d)
            ds[j] = d
        replay(D, r, tuple(sorted(ds)), stats)


def boundary(limit, stats):
    # No spare columns, including nonzero remainders of the group sizes.
    for g in range(1, limit+1):
        D = 6*g
        for f in range(2*g):
            for b in range(3*g):
                r = 3*f+2*b
                if 0 < r < D:
                    replay(D, r, (2*g,)*f+(3*g,)*b, stats)
    for j in range(1, limit+1):
        # Critical odd count. The two perturbations also test rounding.
        s = 2*j+1
        r = 3*s
        D = 1000*r*s
        replay(D, r, (D*2//3,)*(2*s), stats)
        for tail in (0, 1, j):
            r = 3*s+tail
            D = 6*((1000*r*s+5)//6)
            ds = (2*D//3+1,)*(2*s)+(D-1,)*tail
            replay(D, r, ds, stats)
        # All short periods have the same first-row deficit.
        D = 1000*(j+1)
        replay(D, j+1, (1000*j,)*j, stats)
        # The almost-half task frees a source or supplies one itself.
        for b in (0, 1, j):
            r = 2*j+2*b+j
            D = 1000*r*j
            ds = (D//2,)*b+(D//2+1,)*j+(D-1,)*j
            replay(D, r, ds, stats)
        # Many medium jobs, with the most urgent ones retired early.
        r = 10*j
        D = 1000*r*(2*j)
        ds = (D//2-D//50,)*(3*j)+(D-D//3,)*(2*j)
        replay(D, r, ds, stats)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--trials", type=int, default=5000)
    parser.add_argument("--limit", type=int, default=16)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("run without -O")
    stats = Counter()
    boundary(args.limit, stats)
    print("boundary", dict(stats), flush=True)
    stats = Counter()
    trials(args.trials, Random(20817), stats)
    print("random", dict(stats))


if __name__ == "__main__":
    main()
