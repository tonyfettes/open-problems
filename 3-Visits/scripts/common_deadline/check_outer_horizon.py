#!/usr/bin/env python3
"""Mixed-horizon schedules with no bound on the retained outer pair count."""
import argparse
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement as lists
from pathlib import Path
from random import Random

from check_two_retained_init import replay_chain
from check_hall_chains import verify

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "mixed_horizon"))
from check_second_visit_exchange import core, restore
from check_mixed_horizon import construct as small, density


def high_rows(D, r, s, E, t, v, h, stats, chain, u=0):
    """The separated outer ranks allow h active tasks with only one row date."""
    n = len(E)
    a, low, R = t-h, t-2*h, n-t
    d = r-a
    g = a-2*u
    assert 0 < h <= a <= r and 0 <= u and R <= g and 2*n <= D
    assert all(e >= 2*D+min(2*i-1, low+i) for i, e in enumerate(E[u:t], 1))
    assert all(k >= max(i, R-i) for i, k in enumerate(s[d:r-h], 1))
    assert s[-h] >= D+R-g and (not d or s[d-1] <= D-2*r)
    common = [[3*i+1, 3*i+2, 3*i+3] for i in range(u)]
    common += [[3*u+i, 3*u+g+i, D+low+i] for i in range(1, g+1)]
    common += [[i, D+i, 2*D+i] for i in range(2*a-u+1, D+1)]
    common = common[d:]+common[:d]
    middle = [[D+i, 2*D+i+min(i, t-u), 3*D+R+i] for i in range(1, low+1)]
    middle += [[D+low+g+i, 3*D+R+low+i, 3*D+2*n-h+i] for i in range(1, h+1)]
    outer = []
    for i in range(1, n+1):
        if i <= u:
            f = D+a+g+i
        elif i <= t:
            f = 2*D+min(2*(i-u)-1, low+i-u)
        else:
            f = 3*D+i-t
        outer.append([f, 3*D+R+a+i, 3*D+2*n+i])
    rows = common+middle+outer
    ds = tuple(D+i for i in s)+tuple(E)
    verify(D, r, ds, rows)
    if chain:
        replay_chain((D,)*(D-r)+ds, rows, D-r, range(D, D+t), 3*D+v, None)
    stats["high"] += 1
    return rows


def build(D, r, s, E, stats, chain, high):
    n = len(E)
    t, v = max((j-max(0, e-3*D), max(0, e-3*D)) for j, e in enumerate(E, 1))
    if high:
        h, u = high
        return high_rows(D, r, s, E, t, v, h, stats, chain, u)
    c = max([0]+[j-(e-2*D+1)//2 for j, e in enumerate(E[:t], 1)])
    u = min(c, t//2)
    x, g = c-u, t-2*u
    a, R = t+x, n-t
    z = max(0, R-g)
    W = sum(F(3*i, D+i) for i in s)
    if 2*s[-1] <= D:
        assert W >= t+F(c, 2)+F(3*R, 4) and 3*n <= 4*r
    assert 1 <= t <= a <= r and 2*n <= D
    assert a == r or s[r-a-1] <= D-2*r
    assert all(d >= max(i, R) for i, d in enumerate(s[r-a:], 1))
    assert all(d >= R+u for d in s[r-u:])
    stats["mixed"] += 1
    stats["shift"] += z > 0 and u > 0
    stats["first row outer"] += x > 0
    stats["max donors"] = max(stats["max donors"], t-x)
    stats["odd tight"] += c == t and t % 2 == 1
    common = [[3*i+1, 3*i+2, 3*i+3] for i in range(u)]
    outer = [[] for _ in E]
    for j in range(x):
        outer[j] = [3*u+j+1]
    for j in range(1, g+1):
        common.append([3*u+x+j, 3*u+x+g+j, D+a+j])
    for j in range(1, u+1):
        outer[x+j-1] = [D+a+g+z+j]
    for j in range(1, t-u+1):
        idx = c+j-1 if j <= t-c else j-(t-c)-1
        outer[idx].append(2*D+2*j-1)
    low = [[D+i, 2*D+i+min(i, t-u)+(z if i > a-u else 0), 3*D+R+i]
           for i in range(1, a+1)]
    occupied = {t for row in common+low+outer for t in row}
    free = [[j for j in range(i*D+1, (i+1)*D+1) if j not in occupied] for i in range(3)]
    for f, m, l in zip(*free, strict=True):
        assert l-m <= D and m-f <= D
        common.append([f, m, l])
    d = r-a
    common = common[d:] + common[:d]
    for j in range(t, n):
        outer[j].append(3*D+1+j-t)
    for k, idx in enumerate([*range(x, c), *range(c, n)], 1):
        outer[idx].append(3*D+R+a+k)
    for j in range(n):
        outer[j].append(3*D+2*n+j+1)
    rows = common + low + outer
    ds = tuple(D+i for i in s)+tuple(E)
    verify(D, r, ds, rows)
    if chain:
        replay_chain((D,)*(D-r)+ds, rows, D-r, range(D+x, D+t), 3*D+v, None)
        stats["chains"] += 1
    return rows


def check(D, s, E, stats, chain=True, high=0):
    r = len(s)
    assert D >= 4*r and r and sorted(s) == list(s) and 1 <= s[0] <= s[-1] <= D
    assert sorted(E) == list(E) and all(d >= 2*D for d in E)
    ds = [D]*(D-r)+[D+i for i in s]+list(E)
    assert density(ds) <= 1
    counts, tail = core(ds)
    if sum(counts) <= 3*D:
        stats["short"] += 1
        return small(ds, Counter())
    n = sum(i > 0 for i in counts[D:])
    rows = build(D, r, s, E[:n], stats, chain, high)
    assert all(counts[:D])
    stats["omitted outer"] += n < len(E)
    keep = [row[:k] for row, k in zip(rows, counts)]
    ranks = {t: i for i, t in enumerate(sorted(t for row in keep for t in row), 1)}
    word = [tuple(ranks[t] for t in row) for row in keep] + [()]*(len(E)-n)
    restore(ds, word, tail, Counter())


def run(args):
    stats = Counter()
    for r in range(1, args.limit+1):
        D = 4*r
        for s in lists(range(1, D//2+1), r):
            budget = sum(F(i, D+i) for i in s)
            for n in range(1, 4*r//3+1):
                for E in lists(range(2*D, 3*D+2*n), n):
                    if D*density(E) <= budget:
                        check(D, s, E, stats)
    print("bounded", dict(stats), flush=True)
    stats = Counter()
    rng = Random(11709)
    for _ in range(args.trials):
        r = rng.randint(2, 36)
        D = rng.choice([4*r, 7*r, rng.randint(4*r, 12*r)])
        s = sorted(rng.randint(1, D//2) if rng.randrange(2) else D//2 for _ in range(r))
        budget = sum(F(i, D+i) for i in s)
        E = []
        for _ in range(2*r):
            d = rng.choice([2*D, 2*D+1, 3*D, 3*D+rng.randrange(r), rng.randint(2*D, 4*D)])
            if F(D, d) <= budget:
                E.append(d)
                budget -= F(D, d)
        if budget:
            E.append(max(2*D, -(-D//budget)))
        check(D, s, sorted(E), stats, stats["chains"] < 200)
    print("seeded", dict(stats), flush=True)
    stats = Counter()
    for r in range(22, 51):
        for D in (4*r, 7*r):
            s = [1, 2]+[D]*(r-2)
            E = [2*D+2*r]*r+[3*D+1]
            assert E[-1] == 3*D-2*r+2*len(E)-1 and E[-2] <= 3*D-2
            counts, _ = core([D]*(D-r)+[D+i for i in s]+E)
            assert sum(counts) == 3*D+3 and all(counts)
            check(D, s, E, stats)
            assert stats["max donors"] == r
            check(D, [1, 1]+[D]*(r-2), E, stats, high=(1, 0))
            if r >= 23:
                check(D, [1, 1]+[D]*(r-2), [2*D]+E[1:], stats, high=(1, 1))
    for r in range(2, 20):
        D = 4*r
        for t in range(2, r+1):
            for h in range(1, t//2+1):
                a = t-h
                for u in range(a//2+1):
                    g = a-2*u
                    for R in sorted({0, g}):
                        s = [D//2]*(r-h)+[D+R-g]*h
                        E = [2*D]*u+[2*D+min(2*i-1, a-h+i) for i in range(1, t-u+1)]
                        E += [3*D+j for j in range(1, R+1)]
                        high_rows(D, r, s, E, t, R, h, stats, chain=(r <= 8), u=u)
    for r in range(10, 101, 10):
        D, t = 8*r, 4*r//5
        ds = [D]*(D-r)+[7*D//4]*r+[2*D+1]*t
        assert density(ds) <= 1 and sum(core(ds)[0]) == 3*D-r+2*t
        assert t+(t-1-t//2) > r and 3*D//4 < D-r
    print("unbounded family", dict(stats))
    stats = Counter()
    for b in (72, 100, 200):
        r, D = 2*b, 14*b
        s = [D//2]*r
        E = [3*D-r-2]*b+[3*D+3*j for j in range(b, r+1)]
        assert all(e <= 3*D+3*j for j, e in enumerate(E))
        assert max(j for j, e in enumerate(E, 1) if e < 3*D-2*r+2*j-1) == b
        counts, _ = core([D]*(D-r)+[D+i for i in s]+E)
        assert tuple(counts) == (3,)*D+(1,)*b+(0,)*(b+1)
        check(D, s, E, stats, chain=(b == 72))
    print("reduced family", dict(stats))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=2)
    parser.add_argument("--trials", type=int, default=50)
    if not __debug__:
        parser.error("enable assertions")
    run(parser.parse_args())
