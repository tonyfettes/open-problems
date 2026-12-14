#!/usr/bin/env python3
"""Exact calendar checks for one- and three-visit demands at a cut."""

import argparse
import math
import random
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate

from check_one_spare_day import verify_schedule
from check_tight_horizon import density


def construct(D, core, tail, stats):
    """Mixed cut with m>0 and 3m + L = D-1, excluding reductions in Section 1."""
    a, extra = divmod(D, 3)
    m = sum(3*d <= D for d in core)
    n = len(core)
    r = a-m
    E = D*density(core)-(D-1)
    assert 0 < m < a and D-1 == n+2*m
    assert 0 <= E <= 1 and E+D*density(tail) <= 1
    assert 2*core[m] > D and (m > 1 or core[-1] == D)
    assert not extra or core[-extra] == D
    dates = {}

    def add(i, *days):
        for t in days:
            assert 1 <= t and t not in dates, (i, t, D, core)
            dates[t] = i

    def finish(done=0):
        last = [0]*(n+len(tail))
        ds = core+tail
        seq = []
        for t in sorted(dates):
            i = dates[t]
            assert t-last[i] <= ds[i], (D, core, tail, i, last[i], t)
            seq.append(i)
            last[i] = t
        for j in range(done, len(tail)):
            assert len(seq)+1 <= tail[j]
            seq += [n+j]*3
        return seq

    def later(x, y=None):
        if not tail:
            return finish()
        assert 1 <= x <= D
        add(n, D+x, 2*D+x, 3*D+1)
        if y is not None and len(tail) >= 2:
            assert 2 <= y <= D
            add(n+1, D+y, 2*D+y, 3*D+2)
            return finish(2)
        return finish(1)

    stats["D mod 3 = "+str(extra)] += 1
    if not E:
        stats["exact"] += 1
        for i in range(m):
            add(i, i+2, a+i+2, 2*a+i+2)
        free = [i for i in range(2, D+1) if i not in dates]
        for i, j in enumerate(free, m):
            add(i, j, D+j, 2*D+j)
        return later(1, 2)

    if tail and m == 1 and 2*E < 1:
        stats["early triple"] += 1
        add(0, 1, 2, 3)
        g = [D-d for d in core[1:] if d < D]
        c = list(accumulate(g, initial=4))
        assert c[-1]+max(g, default=0) <= D, (D, core)
        for i in range(1, len(c)):
            add(i, c[i], D+c[i-1], 4 if i == 1 else 2*D+c[i-2])
        untouched = sorted(set(range(5, D+1)).difference(c))
        for i, col in enumerate(untouched, len(c)):
            add(i, col, D+col, 2*D+col)
        return later(1, 2)

    # Rows of lengths a, a, a+extra, repeated three times.
    def put(i, *cells):
        for row, col in cells:
            block, offset = divmod(row-1, 3)
            assert 1 <= col <= a+extra*(offset == 2)
            add(i, D*block+a*offset+col)

    h = [0]+[D-d for d in core[m:n-extra]]
    assert len(h) == 3*r
    steps = [x for x in h[3::3] if x]
    p = len(steps)
    q = [a-d for d in core[:m] if d < a]
    s = len(q)
    c = list(accumulate(q, initial=1))
    U = c[-1]
    u = list(accumulate(steps, initial=U))
    if any(u[i]+h[3*i+2] > a+extra for i in range(p+1)):
        stats["uniform"] += 1
        b = h[1]
        assert (not tail and not s and not extra and (p+1)*b == a and
                h[1:] == [b]*(3*p+2)+[0]*(3*(r-p-1))), (D, core)
        for j in range(3*(3*p+2)):
            add(m+j%(3*p+2), (j+1)*b)
        free = [j for j in range(1, a+1) if j % b]
        for i, j in enumerate(free[:m]):
            add(i, j, a+j, 2*a+j)
        for i, j in enumerate(free[m:], p+1):
            for k in range(3):
                t = j+k*a
                add(m+3*i-1+k, t, D+t, 2*D+t)
        return finish()

    if not s and steps and steps[0] == 1:
        stats["enlarged first step"] += 1
        u = [1]+[x+1 for x in u[1:]]
    assert u[p] <= a and all(u[i]+h[3*i+2] <= a+extra for i in range(p+1))
    stats["both move"] += min(s, p) > 0
    if s:
        R = c[s-1]
        put(0, (1, 1), (1, c[1]), (2, 1))
        for j in range(2, s+1):
            put(j-1, (1, c[j]), (2, c[j-1]), (3, c[j-2]))
    else:
        R = 2
        put(0, (1, 1), (1, 2), (2, 2))
    free = sorted(set(range(1, a+1)).difference(c, u, [R]))
    fixed = m-max(1, s)
    assert len(free) == fixed+r-1-p
    for i, j in enumerate(free[:fixed], m-fixed):
        put(i, (1, j), (2, j), (3, j))
    for k in range(extra):
        add(n-extra+k, D-k, 2*D-k, 3*D-k)
    for i, j in enumerate(free[fixed:], p+1):
        for k in range(3):
            put(m+3*i-1+k, (1+k, j), (4+k, j), (7+k, j))

    move = bool(tail) and 3*E <= 1
    stats["moved for tail"] += move
    put(m, (2, U), (3, max(R, U)), (5, u[p]) if move else (4, R))
    put(m+1, (3, min(R, U)), (4, u[p]), (6 if move else 5, u[p]))
    for i in range(1, p+1):
        for k in range(3):
            final = (7+k, u[i-2]) if i >= 2 else (5+k+(move and k == 2), R)
            put(m+3*i-1+k, (1+k, u[i]), (4+k, u[i-1]), final)
    if not tail:
        return finish()
    if m == 1:
        assert 2*E >= 1
        x = next(j for j in range(2*a+1, D+1) if D+j not in dates)
        return later(x)
    assert fixed or s >= 2
    w = free[0] if fixed else 1
    if s >= 2:
        w = 1
    assert w not in (R, U)
    return later(R if move else w, a+w)


def exhaustive(limit):
    count = tails = equality = multi = 0
    stats = Counter()
    for D in range(6, limit+1):
        unit = math.lcm(*range(1, D+1))
        w = [0]+[unit//d for d in range(1, D+1)]
        a, extra = divmod(D, 3)
        for m in range(1, a):
            n = D-1-2*m
            ds = [D]*n
            required = max(extra, int(m == 1))

            def extend(i, lo, room):
                nonlocal count, tails, equality, multi
                if i == n-required:
                    rem = room-required*w[D]
                    count += 1
                    equality += rem == 0
                    multi += len(set(ds)) > 3
                    verify_schedule(3, ds, construct(D, ds, [], stats))
                    if rem:
                        for k in (1, 2, 3, 7):
                            tail = [max(D+1, (unit*k+rem-1)//rem)]*k
                            verify_schedule(3, ds+tail, construct(D, ds, tail, stats))
                            tails += 1
                    return
                if i < m:
                    hi = a
                    reserve = (m-i-1)*w[a]+(n-m)*w[D]
                else:
                    hi = D
                    lo = max(lo, D//2+1)
                    reserve = (n-i-1)*w[D]
                if room <= reserve:
                    return
                for d in range(max(lo, (unit-1)//(room-reserve)+1), hi+1):
                    ds[i] = d
                    extend(i+1, d, room-w[d])

            extend(0, 1, unit)
    print("through", limit, "cores", count, "equality", equality,
          "four or more deadlines", multi, "tails", tails, dict(stats), flush=True)


def seeded(trials):
    rng = random.Random(12068)
    stats = Counter()
    for _ in range(trials):
        D = rng.randint(9, 360)
        a, extra = divmod(D, 3)
        m = rng.randint(1, min(a-1, a//max(1, extra)))
        ds = [a]*m+[D]*(D-1-3*m)
        room = 1-density(ds)
        for i in rng.sample(range(len(ds)-max(1, extra)), min(len(ds)-max(1, extra), 12)):
            lo = max(1 if i < m else D//2+1, math.ceil(1/(room+F(1, ds[i]))))
            d = rng.randint(lo, ds[i])
            room -= F(1, d)-F(1, ds[i])
            ds[i] = d
        ds.sort()
        tail = []
        if room > 0:
            k = rng.randint(1, 10)
            for j in range(k, 0, -1):
                d = rng.randint(max(D+1, math.ceil(j/room)), math.ceil((j+1)/room))
                tail.append(d)
                room -= F(1, d)
            tail.sort()
        verify_schedule(3, ds+tail, construct(D, ds, tail, stats))
    print("seeded", trials, dict(stats), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=21)
    parser.add_argument("--trials", type=int, default=1000)
    args = parser.parse_args()
    exhaustive(args.limit)
    seeded(args.trials)
