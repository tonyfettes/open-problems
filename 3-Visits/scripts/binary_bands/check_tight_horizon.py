#!/usr/bin/env python3
"""Replay the interior cut in tight_horizon.md on exact and seeded inputs."""

import argparse
import math
import random
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate

from check_one_spare_day import calendar, verify_schedule
from check_deficiency_one import construct as one_free_column


def density(ds):
    return sum(F(k, d) for d, k in Counter(ds).items())


def construct(core, tail, stats, D=None):
    """D >= 5 is needed only by the imported one-free-column checker."""
    if D is None:
        D = core[-1]
    n = len(core)
    a, odd = divmod(D, 2)
    m = sum(d <= a for d in core)
    E = D*density(core)-(D-1)
    assert n+m == D-1 and tail and tail[0] > D
    assert 0 <= E < 1 and E+D*density(tail) <= 1
    if D > core[-1]:
        assert not odd and m and tail
        stats["no deadline at cut"] += 1
        if m == 1:
            assert core[-1] == D-1 and not sum(2*d < D for d in core)
            return construct(core, tail, stats)
    if E == 0 and not m:
        stats["one free column"] += 1
        return one_free_column(D, tail)
    dates = {}

    def put(i, *days):
        for day in days:
            assert day not in dates and day >= 1
            dates[day] = i

    def repeat(i, x):
        put(i, x, D+x, 2*D+x)

    def finish(taken):
        seq = [dates[t] for t in sorted(dates)]
        for j in range(n+taken, n+len(tail)):
            assert len(seq)+1 <= tail[j-n]
            seq.extend([j]*3)
        return seq

    if E == 0:
        assert not odd and m < a
        stats["opposite columns"] += 1
        for i in range(m):
            put(i, 2+i, a+2+i, D+2+i)
        long = [j for j in range(1, D+1)
                if j != 1 and not (2 <= j <= m+1 or a+2 <= j <= a+m+1)]
        for i, col in enumerate(long, m):
            repeat(i, col)
        if len(tail) >= 3 and tail[2] == 3*D:
            assert tail == [3*D]*3
            last = list(range(n, n+3))
            return [dates[t] for t in sorted(dates)] + last*3
        x, y = 1, a+2
    elif not m or (m == 1 and 2*E < 1):
        stats["no short" if m == 0 else "one short"] += 1
        t = 1 if not m else 3
        if m:
            put(0, 1, 2, 3)
        h = [D-d for d in core[m:] if d < D]
        c = list(accumulate(h, initial=t))
        assert all(x+g <= D for x, g in zip(c[1:], h)), (core, h)
        if m:
            assert c[-1]+max(h, default=0) <= D, (core, h)
        for j in range(1, len(c)):
            i = m+j-1
            put(i, c[j], D+c[j-1])
            if j >= 2:
                put(i, 2*D+c[j-2])
            else:
                put(i, D+c[-1] if m else 1)
        untouched = set(range(t+1, D+1)).difference(c)
        for i, col in enumerate(sorted(untouched), m+len(h)):
            repeat(i, col)
        if not m:
            put(n, D+c[-1], 2*D+c[-1], 3*D+1)
            if len(tail) > 1:
                put(n+1, 2*D+c[-2], 3*D+2, 3*D+3)
            return finish(min(2, len(tail)))
        x, y = 1, 2
    else:
        move = 2*E < 1
        row_stats = Counter()
        dates = calendar(core, D, row_stats, move_last=move)
        assert not row_stats["uniform"]
        if move:
            stats["moved B"] += 1
            x, = [j for j in range(1, a+1) if D+j not in dates]
            assert F(x-1) <= D*E
            y = next(j for j in range(a+1, D+1) if D+j not in dates)
        else:
            stats["late tail"] += 1
            x = next(j for j in range(a+1, D+1) if D+j not in dates)
            put(n, D+x, 2*D+x, 3*D+1)
            return finish(1)

    put(n, D+x, 2*D+x, 3*D+1)
    if len(tail) > 1:
        put(n+1, D+y, 2*D+y, 3*D+2)
    return finish(min(2, len(tail)))


def exhaustive(limit):
    stats = Counter()
    count = equality = 0
    for D in range(6, limit+1):
        # All sorted cores of density < 1, even if no task has deadline D.
        a = D//2
        unit = math.lcm(*range(1, D+1))
        w = [0]+[unit//d for d in range(1, D+1)]
        for m in range(a):
            n = D-1-m
            ds = [D]*n

            def extend(i, low, room):
                nonlocal count, equality
                if i == n:
                    budget = F(room, unit)
                    count += 1
                    for k in (1, 2, 3, 7):
                        d = max(D+1, math.ceil(k/budget))
                        tail = [d]*k
                        equality += k == d*budget
                        word = construct(ds, tail, stats, D)
                        verify_schedule(3, ds+tail, word)
                    return
                hi = a if i < m else D
                reserve = ((m-i-1)*w[a]+(n-m)*w[D] if i < m
                           else (n-i-1)*w[D])
                if room <= reserve:
                    return
                low = max(low, 1 if i < m else a+1, unit//(room-reserve)+1)
                for d in range(low, hi+1):
                    ds[i] = d
                    extend(i+1, d, room-w[d])

            if unit > m*w[a]+(n-m)*w[D]:
                extend(0, 1, unit)
    print("horizons 6 through", limit, "cores", count, "schedules", 4*count,
          "equality", equality, dict(stats), flush=True)


def seeded(trials):
    rng = random.Random(926)
    stats = Counter()
    exact = 0
    for _ in range(trials):
        D = rng.randint(6, 300)
        a = D//2
        m = rng.randrange(a)
        core = [a]*m + [D]*(D-1-2*m)
        budget = 1-density(core)
        for i in rng.sample(range(len(core)-1), min(8, len(core)-1)):
            old = F(1, core[i])
            lo = max(1 if i < m else a+1, int(1/(budget+old))+1)
            core[i] = rng.randint(lo, core[i])
            budget -= F(1, core[i])-old
        core.sort()
        k = rng.randint(1, 16)
        tail = []
        for j in range(k, 0, -1):
            d = rng.randint(max(D+1, math.ceil(j/budget)), math.ceil((j+1)/budget))
            tail.append(d)
            budget -= F(1, d)
        tail.sort()
        exact += budget == 0
        verify_schedule(3, core+tail, construct(core, tail, stats))
    print("seeded", trials, "equality", exact, dict(stats), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=16)
    parser.add_argument("--trials", type=int, default=1000)
    args = parser.parse_args()
    exhaustive(args.limit)
    seeded(args.trials)
