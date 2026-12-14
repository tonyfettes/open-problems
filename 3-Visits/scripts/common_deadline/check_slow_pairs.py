#!/usr/bin/env python3
"""Construct and replay the calendars in slow_pairs.md, using exact integers."""

import argparse
from collections import Counter
from fractions import Fraction as F
from random import Random


def construct(D, r0, ds, stats):
    # The input has D-r0 additional tasks at D. Track even the labels rounded
    # down to D so that replay checks the supplied multiset of deadlines.
    assert 4*r0 <= D and 0 <= r0
    assert tuple(sorted(ds)) == ds and all(D < d <= 2*D for d in ds)
    assert sum(F(D, d) for d in ds) <= r0
    n = D-r0+len(ds)
    g = n-D
    jobs = []

    def record(d, *dates):
        jobs.append((d, dates))

    def column(d, p):
        record(d, p, D+p, 2*D+p)

    if g <= 0:
        stats["round robin"] += 1
        for p, d in enumerate((D,)*(D-r0)+ds, 1):
            column(d, p)
        return jobs

    def retire(count):
        for i in range(count):
            record(D, 3*i+1, 3*i+2, 3*i+3)

    k = 0
    for d in ds:
        if d-D > k and k < 3*g:
            k += 1
    # In a sorted list the k largest also pass q_i >= i.
    b = len(ds)-k
    r = r0-b
    short = (D,)*(D-r0)+ds[:b]
    ds = ds[b:]
    assert all(d-D >= j for j, d in enumerate(ds, 1))
    if k == 3*g:
        stats["opening"] += 1
        retire(g)
        for p, d in enumerate(short[g:]+ds, 3*g+1):
            column(d, p)
        return jobs

    stats["tightened"] += bool(b)
    P = r-g
    G, m = 3*P, 2*g-r
    R = G+m
    assert G >= 0 and m > 0 and G+2*m == k
    q = [d-D for d in ds]
    h = sum(3*u < 4*r for u in q)
    if b:
        assert any(x <= j for j, x in enumerate(q, 1))
    assert sum(min(F(D-u, D+u), F(1, 3)) for u in q)+F(h, 6) <= P
    assert h <= G
    retire(P)
    used = set(range(1, G+1))

    def reserve(p):
        assert 1 <= p <= D and p not in used
        used.add(p)

    # The earliest h guards keep their place, then come at most m
    # guards with q >= D/2. The rest are sorted by deadline.
    active = [j for j in range(G) if 2*q[j] >= D][:m]
    take = set(active)
    order = list(range(h))+active+[j for j in range(h, G) if j not in take]
    assert sorted(order) == list(range(G))
    assert all(x <= q[j] for x, j in enumerate(order, 1))
    stats["reordered"] += order != list(range(G))
    a = [2*D-ds[G+2*i] for i in range(m)]
    assert all(D-2*z >= h+2*i for i, z in enumerate(a, 1))

    # Each positive pair goes into a path. Equal double periods at
    # the end can instead use one column per pair.
    groups = []
    i = 0
    while i < m and a[i]:
        j = active[len(groups)]
        first = i
        room = q[j]-R
        special = a[i] > room
        if special:
            stats["special pair"] += 1
            stats["special after tight guards"] += bool(h)
            i += 1
        else:
            while i < m and a[i] and a[i] <= room:
                room -= a[i]
                i += 1
        assert i > first
        stats["longer path"] += i-first > 1
        groups.append((special, first, i))
    stats["multiple paths"] += len(groups) > 1

    # A pair has bridge dates p, 2D+y and a tail date, and a single
    # middle date D+p followed by two tail dates for its partner.
    paths = []
    for l, (special, first, last) in enumerate(groups, 1):
        x = h+l
        if special:
            p = (D+h)//2+l
            reserve(p)
            paths.append([(first, x, p)])
        else:
            paths.append([])
    for l, (special, first, last) in enumerate(groups, 1):
        if special:
            continue
        y = h+l
        for z in range(first, last):
            p = y+a[z]
            while p in used:
                p += 1
            reserve(p)
            paths[l-1].append((z, y, p))
            y = p

    end = list(range(1, G+1))
    links = []
    for l, path in enumerate(paths):
        links.extend(path)
        end[h+l] = path[-1][-1]
    if i < m:
        stats["double pairs"] += 1
        p = G+1
        for z in range(i, m):
            while p in used:
                p += 1
            reserve(p)
            links.append((z, p, p))
    assert len(used) == R
    rank = {p: j for j, p in enumerate(sorted(used), 1)}
    for x, j in enumerate(order, 1):
        p = end[x-1]
        record(ds[j], D+x, 2*D+p, 3*D+rank[p])
    for z, y, p in links:
        record(ds[G+2*z], p, 2*D+y, 3*D+R+z+1)
        record(ds[G+2*z+1], D+p, 3*D+rank[y], 3*D+k+z+1)
    fixed = [p for p in range(1, D+1) if p not in used]
    for d, p in zip(short[P:], fixed, strict=True):
        column(d, p)
    return jobs


def replay(D, r0, ds, stats):
    try:
        jobs = construct(D, r0, ds, stats)
        assert sorted(d for d, _ in jobs) == [D]*(D-r0)+list(ds)
        visited = set()
        for d, (x, y, z) in jobs:
            assert 0 < x <= d and 0 < y-x <= d and 0 < z-y <= d, (d, x, y, z)
            visited.update((x, y, z))
        assert len(visited) == 3*len(jobs)
        stats["calendars"] += 1
    except Exception:
        print("failed D, r0, ds", D, r0, ds)
        raise


def small(limit, stats):
    # Exercise every list of slow tasks at n>D for
    # its least integral vacancy r0, including nonminimal profiles.
    for D in range(4, limit+1):
        cap = D//4
        periods = list(range(D+1, 2*D+1))
        costs = {d: F(D, d) for d in periods}

        def visit(prefix, lo, cost):
            r = -(-cost.numerator//cost.denominator)
            if len(prefix) > r:
                replay(D, r, prefix, stats)
            if cost+F(1, 2) > cap:
                return
            for j in range(lo, len(periods)):
                d = periods[j]
                if cost+costs[d] <= cap:
                    visit(prefix+(d,), j, cost+costs[d])

        visit((), 0, F(0))


def random_cases(count, stats):
    rng = Random(847)
    for index in range(count):
        r = rng.randint(1, 70)
        D = 4*r+rng.randrange(4 if index % 2 else 3*r)
        k = rng.randint(r, 2*r)
        ds = [2*D]*k
        room = F(2*r-k, 2)
        for i in range(k):
            cap = room+F(1, 2)
            least = max(D+1, -(-D*cap.denominator//cap.numerator))
            d = rng.choice((least, 2*D, rng.randint(least, 2*D),
                            max(least, D+rng.randrange(1, r+1)),
                            max(least, (3*D)//2+rng.randrange(-1, 3))))
            ds[i] = d
            room = cap-F(D, d)
        replay(D, r, tuple(sorted(ds)), stats)


def boundary(limit, stats):
    for r in range(1, limit+1):
        # At every scale the first family reserves low guard columns
        # before using the special pairs. The second has mixed lengths.
        replay(36*r, 9*r, (37*r,)*r+(59*r,)*(13*r), stats)
        replay(28*r, 7*r, (44*r,)*(7*r)+(55*r,)*(5*r), stats)
        for D in range(4*r, 4*r+3):
            for k in (r+1, 3*r//2, 3*r//2+1, 2*r-1, 2*r):
                d = max(D+1, -(-D*k//r))
                replay(D, r, (d,)*k, stats)
            # A long prefix whose first waits cannot all be moved
            # beyond D. Only one day of displacement is available.
            if r >= 4:
                replay(D, r, (D+1,)*(r//2)+(2*D,)*r, stats)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=15)
    parser.add_argument("--boundary", type=int, default=30)
    parser.add_argument("--trials", type=int, default=1000)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("run without -O")
    for name, test, count in (("small", small, args.limit),
                              ("boundary", boundary, args.boundary),
                              ("random", random_cases, args.trials)):
        stats = Counter()
        test(count, stats)
        print(name, dict(stats), flush=True)


if __name__ == "__main__":
    main()
