#!/usr/bin/env python3
"""Reconstruct the orders in wrapped_rows.md and audit the resulting visits."""

import argparse
import math
import random
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate, combinations_with_replacement
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "density_bounds"))
from check_scaled_bands import density, interleave, unit_short, upper, verify_schedule
from check_minimum_minus_two import columns


def band(ds, stats, audit=True):
    """Sorted list, density <= 1, 5*U+3*V <= n+3, 7*max <= 9*(min+1) outside unit cases."""
    n = len(ds)
    U, V = n-ds[0], ds[-1]-n
    if U <= 0:
        stats["cyclic"] += 1
        return list(range(n))*3
    if V <= 1:
        stats["unit long"] += 1
        return upper(ds)
    if U == 1:
        stats["unit short"] += 1
        return unit_short(ds)
    assert 5*U+3*V <= n+3 and 7*ds[-1] <= 9*(ds[0]+1)
    if ds[-2] <= n:
        short = [i for i, d in enumerate(ds) if d < n]
        pos = list(accumulate((n-ds[i] for i in short), initial=1))
        assert pos[-1] <= min(V, ds[0])
        rows = [[0]+short, short+[n-1], short[1:]+[n-1, n-1]]
        stats["one long"] += 1
        return columns(n, n, pos, rows)
    assert n >= 13 and 3*V <= 2*ds[0]

    def fits(s):
        return all(ds[n-j] >= n+s+1-j for j in range(1, s+s//2+1))

    s = next(z for z in range(V, 1, -1) if fits(z))
    t, delta = divmod(s, 2)
    m, k = n-t, s+t
    Q, B = m-ds[t], ds[-1]-m
    prefix = [i for i in range(t) for _ in range(3)]
    if Q <= 0:
        stats["retire"] += 1
        return prefix + list(range(t, n))*3
    if delta:
        prefix.append(t)
    h = next(j for j in range(k+delta+1) if ds[n-1-j] <= n+s-j)
    P = k-h
    assert 0 <= h < k and B >= k and 5*Q+3*B+t <= m+3 and 7*B <= 2*m
    movers = [i for i in range(t, n) if ds[i] < m]
    q = [m-ds[i] for i in movers]
    r, M = len(movers), m-len(movers)
    W = q[delta] if r > delta else 0
    end = list(range(n-k, n))
    pool = list(range(n-k-1, t+r-1, -1))
    assert len(pool) >= Q+W and ds[pool[Q+W-1]] > m
    assert all(ds[i] >= m+j for j, i in enumerate(end, 1))

    # Disjoint sets for the first transition and early thirds.
    reserve, active = pool[:W], pool[W:]
    initial, clip = 1, None
    if delta and h == 0 and W:
        if ds[pool[Q-1]] < m+2:
            stats["unit reserve"] += 1
        elif ds[pool[Q+W-1]] >= m+2:
            initial = 2
            stats["double"] += 1
        else:
            initial, clip = 2, 2
            active = pool[:Q]+pool[Q+W:]
            reserve = pool[Q:Q+W]
            stats["clipped"] += 1

    cap = [ds[i]-m for i in active]
    if clip:
        cap[Q-1] = clip
    assert P >= cap[0] and cap[Q-1] >= initial
    assert all(x >= y for x, y in zip(cap, cap[1:]))
    assert all(ds[i]-m >= cap[Q-1]-delta for i in reserve+end)
    A = list(accumulate(cap, initial=0))
    following = q[initial] if len(q) > initial else 0
    offset = A[Q]-cap[Q-1]+1+(initial-1)*following
    target = offset+sum(q[initial:])
    stats["saved by rounding"] += target <= A[-1] < target+cap[Q-1]-1
    assert A[-1] >= target, (ds, cap, q, A[-1], target)
    if audit:
        u, w = F(Q, m), F(W, m)
        F0 = (1-u)*(P+2*Q)/(m+P)
        G0 = (1-u)*B/(m+B)
        assert F0 <= F(8, 25)
        assert G0 <= F(2, 9)
        assert sum(F(c*(d-m), d) for d, c in Counter(ds[t:]).items()) >= t/(1-u)
        bound = P*F0+h*G0-u
        if delta and h == 0:
            assert bound-2*u*u-(1-u)*P/(m+P) < t
        else:
            assert bound < t
        assert w <= u
    ends = [Q]*initial
    target = offset
    ptr = Q
    for demand in q[initial:]:
        target += demand
        while A[ptr] < target:
            ptr += 1
        ends.append(ptr)
    assert ends[-1] <= M-k-W

    positive = active+reserve+end
    ins = []
    for a in range(3):
        for j in range(delta if a == 2 else 0, r):
            ins.append((a*M+ends[j]-a*q[j], movers[j]))
    assert ins == sorted(ins)
    count = sum(e-2*z < 0 for e, z in zip(ends[delta:], q[delta:]))
    assert count <= cap[Q-1]-delta
    stats["odd" if delta else "even"] += 1
    stats["wrap"] += count > 0
    stats["early thirds"] += count
    stats["nonzero h"] += h > 0
    word = prefix
    used = 0
    triple = positive*3
    for v, label in ins:
        word.extend(triple[used:v])
        word.append(label)
        used = v
    return word+triple[used:]


def split(ds, stats):
    """Prefix and slot rate. The input need not have slack for a suffix."""
    a = ds[0]
    x = [F(a, d) for d in ds]
    share = F(0)
    for m, v in enumerate(x, 1):
        if 9*v < 7:
            break
        share += v
        if share/v <= m+F(7, 10) or (5-3/v)*share >= m+F(1, 10):
            j, S = m, share
    u = x[j] if j < len(ds) else F(0)
    if 9*u <= 7:
        z = F(1)
    else:
        stats["close"] += 1
        eta, L = F(4, 5)-u, S-j*u
        z = 8-9*u
        assert j >= 3 and F(49, 90) < L < F(245, 47)*(j+1)*eta
        assert (S+z-u)/(u*(S+z-1)) <= F(7, 5)
    assert F(4, 5) <= z <= 1 and z+9*u <= 8
    scaled = [int((S+z)/y) for y in x[:j]]
    assert density(scaled) <= 1
    stats["outside rounded 5/4"] += 4*scaled[-1] > 5*scaled[0]+3
    return scaled, (S+z)/a


def construct(ds, stats):
    """Iterative recursion for the unrestricted 1-8/a bound."""
    stack = []
    while True:
        a = ds[0]
        assert density(ds)+F(8, a) <= 1
        scaled, p = split(ds, stats)
        j = len(scaled)
        word = band(scaled, stats)
        verify_schedule(3, scaled, word)
        if j == len(ds):
            break
        assert 0 < p < 1
        stack.append((word, p))
        ds = [int((1-p)*d) for d in ds[j:]]
        stats["splits"] += 1
    for left, p in reversed(stack):
        word = interleave(p, left, word)
    return word


def exhaustive(limit):
    stats = Counter()
    for n in range(13, limit+1):
        unit = math.lcm(*range(1, 2*n))
        cost = [0]+[unit//d for d in range(1, 2*n)]
        for U in range(2, (n-3)//5+1):
            for V in range(2, (n+3-5*U)//3+1):
                lo, hi = n-U, n+V
                if 7*hi > 9*(lo+1):
                    continue
                budget = unit-cost[lo]-cost[hi]
                for rest in combinations_with_replacement(range(lo, hi+1), n-2):
                    if sum(cost[d] for d in rest) <= budget:
                        ds = [lo, *rest, hi]
                        verify_schedule(3, ds, band(ds, stats, audit=False))
                        stats["tested"] += 1
                        stats["outside rounded 5/4"] += 4*hi > 5*lo+3
    print("exhaustive", limit, dict(stats), flush=True)


def boundary(samples):
    rng = random.Random(75391)
    stats = Counter()
    for _ in range(samples):
        U = rng.randint(2, 100)
        V = rng.choice([2, 3, 5, rng.randint(2, 90)])
        n = max(5*U+3*V-3, (7*V+9*U-8)//2)+rng.randint(0, 4)
        hi = rng.choice([V, rng.randint(2, V)])
        target = rng.choice([hi, rng.randint(0, hi), 1, -hi//2, 1-hi//2])
        low = [n-U]*rng.randint(1, 2*hi+1)
        high = [n+V]*rng.choice([1, 2, 3])
        ds = low+[n+hi]*(n-len(low)-len(high))+high
        room = 1-density(ds)
        if room < 0:
            continue
        i = len(low)
        while i < n-len(high) and room >= F(1, (n+hi)*(n+hi-1)):
            dest = rng.choice([target, target, -U, rng.randint(-U, hi-1)])
            dest = min(hi-1, max(-U, dest))
            change = F(1, n+dest)-F(1, n+hi)
            length = min(n-len(high)-i, room//change)
            if not length:
                dest = math.ceil(1/(F(1, n+hi)+room))-n
                change = F(1, n+dest)-F(1, n+hi)
                length = 1
            run = rng.choice([1, length, length])
            ds[i:i+run] = [n+dest]*run
            room -= run*change
            i += run
        ds.sort()
        assert density(ds) <= 1
        verify_schedule(3, ds, band(ds, stats))
        stats["tested"] += 1
        stats["outside rounded 5/4"] += 4*ds[-1] > 5*ds[0]+3
        stats["row boundary"] += 5*U+3*V == n+3
    print("boundary draws", samples, dict(stats), flush=True)


def scales(samples):
    rng = random.Random(967821)
    stats = Counter()
    for _ in range(samples):
        a = rng.randint(9, 170)
        ds, room = [a], F(a-9, a)
        for _ in range(5):
            d = rng.choice([a, 5*a//4, 5*a//4+1, 9*a//7, rng.randint(a, 4*a)])
            j = rng.randint(0, int(room*d))
            ds.extend([d]*j)
            room -= F(j, d)
        ds.sort()
        verify_schedule(3, ds, construct(ds, stats))
        stats["tested"] += 1
        stats["equality"] += room == 0
    print("unrestricted", samples, dict(stats), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", type=int, default=20)
    parser.add_argument("--trials", type=int, default=2000)
    args = parser.parse_args()
    exhaustive(args.all)
    boundary(args.trials)
    scales(args.trials)
