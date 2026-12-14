#!/usr/bin/env python3
"""Check the extra opening visit, the 6/5 band and the bound 1-11/a."""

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
from check_minimum_minus_two import beta


def extra(ds, counts, audit=False):
    """Run the construction under the new cumulative row hypotheses."""
    n = len(ds)
    U, V = n-ds[0], ds[-1]-n
    assert min(U, V) >= 2 and n >= 6*U+V+1
    assert n >= 5*V+U or 2*n >= 9*V+2*U+4
    if ds[-2] <= n:
        # One longer task, with the same chain as in cumulative_rows.md.
        from check_cumulative_rows import columns
        short = [i for i, d in enumerate(ds) if d < n]
        idx = list(accumulate((n-ds[i] for i in short), initial=1))
        assert idx[-1] <= min(V, ds[0])
        L = n-1
        rows = [[short[0]]+short, short+[L], short[1:]+[L, L]]
        counts["one longer"] += 1
        return columns(n, n, idx, rows)

    def fits(s):
        return all(ds[n-j] >= n+s+1-j for j in range(1, s+s//2+1))

    s = next(j for j in range(V, 1, -1) if fits(j))
    t, odd = divmod(s, 2)
    m, k = n-t, s+t
    Q = m-ds[t]
    assert k <= ds[0] and fits(2*t)
    start = [i for i in range(t) for _ in range(3)]
    if Q <= 0:
        counts["repeated"] += 1
        return start + list(range(t, n))*3

    b = t+odd
    W = max(m-ds[b], 0)
    h = next(j for j in range(k+1+odd) if ds[n-1-j] <= n+s-j)
    P, B, C = k-h, V+t, k+odd+Q+W-1
    assert 0 <= h < k and 1 <= P < m
    assert (t*(m+P)+odd*(Q+P)-C*P+W-1)*(m+B) >= h*(B-P)*(m-W)
    if audit:
        def g(x):
            return F(m*x, m+x)
        gain = sum(g(d-m)*r for d, r in Counter(ds[b:]).items()) + odd*g(P)
        lower = F(t*m*m+odd*m*Q, m-Q)+odd*g(P)-F(2*m*m, n**3-n)
        bound = F(m*m*(C*P-W), (m-W)*(m+P))+h*(g(B)-g(P))
        assert gain >= lower > bound

    tail = list(range(n-k, n))
    short = [i for i in range(b, n-k) if ds[i] < m]
    other = list(range(n-k-1, b+len(short)-1, -1))
    cap = [ds[i]-m for i in other]
    assert len(cap) >= Q+W and P >= cap[0] and cap[Q+W-1] > 0
    A = list(accumulate(cap, initial=0))
    target = A[Q+W-1]-W+1
    ends = []
    ptr = Q+W
    for j, i in enumerate(short, 1):
        q = m-ds[i]
        target += q
        limit = min(len(cap), m-k-odd-j-q)
        assert limit >= ptr and A[limit] >= target
        while A[ptr] < target:
            ptr += 1
        assert A[ptr-1] < target <= A[ptr] and ptr <= limit
        counts["at limit"] += ptr == limit
        ends.append(ptr)
    counts["odd" if odd else "even"] += 1
    counts["only extra moves"] += W == 0
    counts["different demands"] += W < Q
    if odd:
        start.append(t)
        assert len(start) == k and Q+1 <= ds[t]

    def row(step):
        used, result = 0, []
        if odd and step < 2:
            used = Q if step == 0 else 0
            result = other[:used]+[t]
        for i, end in zip(short, ends, strict=True):
            nxt = end-step*(m-ds[i])
            assert used <= nxt <= len(other)
            result.extend(other[used:nxt])
            result.append(i)
            used = nxt
        return result+other[used:]+tail

    return start+row(0)+row(1)+row(2)


def first_band(ds, counts):
    a = ds[0]
    i = next((i for i, d in enumerate(ds) if 5*d > 6*a), len(ds))
    share = density(ds[:i])
    b = [math.ceil(share*d) for d in ds[:i]]
    assert density(b) <= 1
    assert i >= 6*(i-b[0])+5*(b[-1]-i)-4
    return i, normalized_word(b, counts), share+F(1, a)


def normalized_word(b, counts):
    i = len(b)
    U, V = i-b[0], b[-1]-i
    if U <= 0:
        word = list(range(i))*3
    elif V <= 1:
        word = upper(b)
    elif U == 1:
        word = unit_short(b)
    else:
        assert density(b) <= 1
        word = extra(b, counts, audit=True)
    verify_schedule(3, b, word)
    return word


def construct(ds, counts):
    stack = []
    while True:
        assert density(ds)+F(11, ds[0]) <= 1
        i, word, r = first_band(ds, counts)
        if i == len(ds):
            break
        counts["splits"] += 1
        assert 0 < r < 1
        stack.append((word, r))
        ds = [int((1-r)*d) for d in ds[i:]]
    for left, r in reversed(stack):
        word = interleave(r, left, word)
    return word


def exhaustive(limit):
    stats = Counter()
    tested = new = 0
    for n in range(15, limit+1):
        unit = math.lcm(*range(1, n+(n-2)//5+1))
        wt = [0]+[unit//d for d in range(1, n+(n-2)//5+1)]
        for U in range(2, n//6+1):
            for V in range(2, min(n-6*U-1, (n-U)//5)+1):
                lo, hi = n-U, n+V
                budget = int(unit*beta(n))-wt[lo]-wt[hi]
                for rest in combinations_with_replacement(range(lo, hi+1), n-2):
                    if sum(wt[d] for d in rest) > budget:
                        continue
                    ds = [lo, *rest, hi]
                    verify_schedule(3, ds, extra(ds, stats))
                    tested += 1
                    new += n < 7*U
    print("rows through", limit, tested, "beyond earlier condition", new, dict(stats), flush=True)


def boundary(samples):
    stats = Counter()
    rng = random.Random(7213)
    count = 0
    for _ in range(samples):
        U, V = rng.randint(2, 70), rng.randint(2, 85)
        n = max(6*U+V+1, 5*V+U)+rng.randint(0, 1)
        t = rng.randrange(1, V//2+1)
        narrow = rng.randrange(3) == 0
        low = [n-U]*rng.choice([1, t, t+1, t+2])
        upper = rng.choice([V, 2*t, min(V, 2*t+1)])
        high = [n+V]*rng.choice([1, 2, 3*t])
        if len(low)+len(high) > n:
            continue
        d = n+rng.randint(1, upper)
        ds = low+[n+upper]*(n-len(low)-len(high))+high
        if density(ds) > beta(n):
            continue
        room = beta(n)-density(ds)
        for i in range(len(low), n-len(high)):
            if narrow and i >= len(low)+1:
                break
            price = 1/(F(1, ds[i])+room)
            x = max(n-U, math.ceil(price), rng.choice([n-U, n-t-1, n-t, d]))
            if narrow:
                x = max(n-U, math.ceil(price), n-(U+t)//2)
            if x <= ds[i]:
                room -= F(1, x)-F(1, ds[i])
                ds[i] = x
        ds.sort()
        assert density(ds) <= beta(n)
        verify_schedule(3, ds, extra(ds, stats, audit=True))
        stats['beyond earlier condition'] += n < 7*U
        count += 1
    print("seeded boundary", samples, count, dict(stats), flush=True)


def scales(samples):
    rng = random.Random(72731)
    stats = Counter()
    eq = 0
    for i in range(samples):
        a = rng.randint(12, 300)
        ds = [a]
        room = F(a-12, a)
        for _ in range(6):
            d = rng.choice([a, 6*a//5, 6*a//5+1, rng.randint(a, 4*a)])
            k = rng.randint(0, int(room*d))
            ds.extend([d]*k)
            room -= F(k, d)
        ds.extend([a]*int(room*a))
        ds.sort()
        eq += density(ds)+F(11, a) == 1
        verify_schedule(3, ds, construct(ds, stats))
    for a in range(12, 301):
        ds = [a]*(a-11)
        verify_schedule(3, ds, construct(ds, stats))
        eq += 1
    print("scaled", samples+289, "equality", eq, dict(stats), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", type=int, default=22)
    parser.add_argument("--trials", type=int, default=1500)
    args = parser.parse_args()
    exhaustive(args.all)
    boundary(args.trials)
    scales(args.trials)
