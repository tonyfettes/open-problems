#!/usr/bin/env python3
"""Exact fixed-count density-boundary check for three visits."""
from functools import lru_cache
from math import lcm
from fractions import Fraction
import sys
import time


def feasible(ds, k=3):
    @lru_cache(None)
    def dfs(st):
        if not st:
            return True
        if st[0][0] <= 0:
            return False
        for t in sorted(set(s for s, d, c in st)):
            if sum(min(c, 1+(t-s)//d) for s, d, c in st if s <= t) > t:
                return False
        # Explore every next label, modulo equality of the complete task state.
        for i, (s, d, c) in enumerate(st):
            if i and st[i-1] == st[i]:
                continue
            nxt = [(S-1, D, C) for j, (S, D, C) in enumerate(st) if j != i]
            if c > 1:
                nxt.append((d, d, c-1))
            if dfs(tuple(sorted(nxt))):
                return True
        return False
    return dfs(tuple(sorted((d, d, k) for d in ds)))


def beta(n):
    return Fraction(4, 3) if n == 2 else 1+Fraction(2, (n-1)*n*(n+1))


def core(n):
    return (n-1,)+(n,)*(n-2)+(n+1,) if n >= 3 else (1, 3)


def run(n):
    # Larger deadlines can be appended using the smaller-count theorem.
    cap = 3*n-3
    target = beta(n)
    L = lcm(*range(1, cap+1), target.denominator)
    lim = int(target*L)
    w = [0]+[L//d for d in range(1, cap+1)]
    cnt = 0
    bad = []
    start = time.monotonic()

    def rec(p, used, low):
        nonlocal cnt
        r = n-len(p)
        if r == 1:
            if used+w[cap] > lim:
                return
            d = max(low, (L+lim-used-1)//(lim-used))
            if d > cap:
                return
            ds = p+(d,)
            slack = lim-used-w[d]
            # Only componentwise minimal qualifying profiles are needed.
            if any(x > 1 and (i == 0 or ds[i-1] < x)
                   and w[x-1]-w[x] <= slack for i, x in enumerate(ds)):
                return
            cnt += 1
            if not feasible(ds):
                bad.append(ds)
                print('bad', n, ds, sum(Fraction(1, x) for x in ds), flush=True)
            return
        # All deadlines at least n permit round robin.
        hi = n-1 if not p else cap
        for d in range(low, hi+1):
            if used+w[d]+(r-1)*w[cap] > lim:
                continue
            rec(p+(d,), used+w[d], d)

    rec((), 0, 1)
    B = core(n)
    assert bad == [B], bad
    for i in range(n):
        if i+1 < n and B[i] == B[i+1]:
            continue
        relaxed = B[:i]+(B[i]+1,)+B[i+1:]
        assert feasible(relaxed), relaxed
    print(n, 'boundary', cnt, 'bad', len(bad),
          'seconds', round(time.monotonic()-start, 3), flush=True)
    return bad


if __name__ == '__main__':
    for n in range(2, int(sys.argv[1])+1):
        run(n)
