#!/usr/bin/env python3
"""Bring some triple dates forward on a two-way split. Verify the mixed and full dates."""

import argparse
from collections import Counter
from fractions import Fraction as F
from math import ceil
from random import Random

from check_second_visit_exchange import audit, core, restore
from check_splitting_pairs import compress, density, schedule


def remainder(q, counts, g):
    """Complementary word with first ranks <= ceil(g*d), return ranks <= g*d."""
    f = [ceil(g*d) for d in q]
    if min(f) == max(f) == len(f):
        assert all(g*d == len(f) for d in q)
        rows = [(i+1, i+1+len(f)) for i in range(len(f))]
    else:
        rows = schedule(f)
    return compress([row[:k] for k, row in zip(counts, rows, strict=True)])


def calendar(triples, q, counts, t):
    """Attempt t retirements, using the latest first dates consistent with the grid."""
    a = len(triples)
    m, n = a-t, a+2*t
    g = density(q)
    lam = 1-g
    if not (0 < g < 1 and 0 <= t < a and lam*q[0] >= n):
        return None
    # The first block has t consecutive triples, then one visit per active triple.
    # Successive ranks in the opening block are distinct chronological positions.
    first = [ceil(i/lam) for i in range(1, n+1)]
    for i, d in enumerate(triples):
        rank = 3*i if i < t else 2*t+i
        first[rank] = min(first[rank], d)
    for i in reversed(range(n-1)):
        first[i] = min(first[i], first[i+1]-1)
    if first[0] < 1:
        return None
    primary = first+[ceil(i/lam) for i in range(n+1, 3*a+1)]
    rows = [tuple(first[3*i:3*i+3]) for i in range(t)]
    rows += [tuple(primary[3*t+i::m]) for i in range(m)]
    if any(not all(0 < y-x <= d for x, y in zip((0,)+row, row))
           for d, row in zip(triples, rows, strict=True)):
        return None

    secondary = remainder(q, counts, g)
    # Keep the hypothetical primary grid beyond the last active triple.
    occupied = set(first)
    end = ceil(n/lam)
    need = sum(counts)
    free = [i for i in range(1, end+1) if i not in occupied][:need]
    free += [1+i//g for i in range(len(free), need)]
    assert len(free) == need
    for i, y in enumerate(free):
        old = 1 + i//g
        assert old <= y and (old == y or y <= q[0])
    rows.extend(tuple(free[i-1] for i in row) for row in secondary)
    ds = triples+q
    for d, row in zip(ds, rows, strict=True):
        assert all(0 < y-x <= d for x, y in zip((0,)+row, row))
    return compress(rows)


def eligible(triples, q, counts):
    a = len(triples)
    w = triples[0]
    g = density(q)
    lam = 1-g
    delta = a-lam*w
    if not (a >= 5 and 0 < delta <= F(1, 2) and 0 < g <= F(1, 2)):
        return None
    t = 3*a+sum(counts)
    if not (t > 3*w and 2*q[0] >= t):
        return None
    if triples[-2] >= w+1 and triples[-1] >= w+2:
        return "two"
    h = sum(d >= w+1 for d in triples)
    if h and 2*delta <= min(1-2*g, g*(h-1)):
        return "one"
    return None


def cases(trials, rng):
    for i in range(trials):
        w = rng.randint(10, 120)
        r = rng.randint(1, (w-1)//2)
        a = w-r
        b = rng.randint(0, min(5*r//2, w-1))
        e = rng.randint(max(1, 2*b-3*r), max(1, 2*b-3*r, b*w//(2*a)+4))
        t, c = 3*w+e, 3*r-2*b+e
        if 2*(b+c) > t-2:
            continue
        cap = (2*t-2)//3
        if t+b > 2*cap+1:
            continue
        low = (2*(t+b+c)+1)//3
        room = F(2*r+1, 2*w)
        if F(b, cap)+F(c, t-1) > room:
            continue
        # Use two or more deadlines, and bias the expenses towards the frontier.
        q = [cap]*b+[t-1]*c
        left = float(room)-b/cap-c/(t-1)
        for k in rng.sample(range(len(q)), k=min(8, len(q))):
            p = q[k]
            end = max((t+b)//2 if k < b else low, int(1/(left+1/p)+.999999999))
            value = rng.choice([end, rng.randint(end, p)])
            left += 1/p-1/value
            q[k] = value
        q.sort()
        counts = [2]*b+[1]*c
        g = density(q)
        if not F(r, w) < g <= room:
            continue
        if i % 3 == 0:
            h = max(2, ceil((w*g-r)*(w+1)), 1+ceil(2*(w*g-r)/g))
            if h >= a or 2*(w*g-r) > 1-2*g:
                continue
            h = rng.randint(h, a-1)
            triples = [w]*(a-h)+[w+1]*h
        else:
            if a < 5:
                continue
            top = (t-2)//2
            triples = [w]+sorted(rng.randint(w, top) for _ in range(a-3))+[top, top]
            if density(triples)+g > 1:
                continue
        assert eligible(triples, q, counts)
        yield triples, q, counts


def many_profiles(trials, rng):
    """Use (4) with several early retirements and complete pairs as the suffix."""
    for _ in range(trials):
        w = rng.randint(25, 180)
        r = rng.randint(1, (w-1)//2)
        a = w-r
        if a < 14:
            continue
        target = rng.randint(2, a//7)
        b = rng.randint(3*r//2+1, 2*(r+target)+2)
        total = 3*a+2*b
        cap = (2*total-2)//3
        low = max((total+b)//2, ceil(F(w*b, r+target)), 2*b)
        if low > cap:
            continue
        q = [low]*b
        j = rng.randint(0, b//2)
        q[b-j:] = sorted(rng.randint(low, cap) for _ in range(j))
        delta = w*density(q)-r
        t = ceil(delta)
        if t < 2:
            continue
        e = t+ceil(2*delta)
        top = (total-2)//2
        if top < w+e:
            continue
        triples = [w]+sorted(rng.randint(w, top) for _ in range(a-1-e))+[top]*e
        if density(triples)+density(q) <= 1:
            yield triples, q, t


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=2000)
    parser.add_argument("--stride", type=int, default=200)
    args = parser.parse_args()
    events = Counter()
    for i, (a, q, counts) in enumerate(cases(args.trials, Random(8807))):
        label = eligible(a, q, counts)
        ds = a+q
        assert density(ds) <= 1
        assert ds == sorted(ds)
        rows = calendar(a, q, counts, 1)
        assert rows is not None, (a, q, counts)
        audit(rows, ds, [3]*len(a)+counts)
        events[label] += 1
        if len(set(a)) >= 4:
            events["at least four triple deadlines"] += 1
        if i % args.stride == 0:
            actual, tail = core(ds)
            assert actual == [3]*len(a)+counts
            restore(ds, rows, tail, Counter())
            events["restored"] += 1
    print("one retirement", dict(sorted(events.items())))
    events = Counter()
    for i, (a, q, t) in enumerate(many_profiles(args.trials, Random(3189))):
        counts = [2]*len(q)
        rows = calendar(a, q, counts, t)
        assert rows is not None, (a, q, t)
        audit(rows, a+q, [3]*len(a)+counts)
        events["calendars"] += 1
        events["maximum retired"] = max(t, events["maximum retired"])
        if i % args.stride == 0:
            actual, tail = core(a+q)
            assert actual == [3]*len(a)+counts
            restore(a+q, rows, tail, Counter())
            events["restored"] += 1
    print("several retirements", dict(sorted(events.items())))


if __name__ == "__main__":
    main()
