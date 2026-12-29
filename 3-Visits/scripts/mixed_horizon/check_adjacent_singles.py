#!/usr/bin/env python3
"""Mixed schedules with two adjacent triple deadlines and c >= T-3W singles."""

import argparse
from collections import Counter
from fractions import Fraction
from random import Random

from check_second_visit_exchange import audit, core, restore


def tail_cut(w, e, pairs, singles):
    """Return counts of tail singles, tail triples, short crossings, all crossings."""
    b, c = len(pairs), len(singles)
    z0 = 0
    # Longest singleton suffix schedulable on the first positions after 3W.
    while z0 < min(c, e) and singles[c-z0-1] >= 3*w+1:
        z0 += 1
    while any(singles[c-z0+i] < 3*w+1+i for i in range(z0)):
        z0 -= 1
    assert z0 < e
    for d in range(e-z0+1):
        z = z0+d
        u = e-z
        x = max(0, u-sum(p >= 2*w+z for p in pairs))
        if u+x <= b:
            return z0, d, x, u
    raise AssertionError


def construct(w, r, h, pairs, singles, events):
    a, b, c = w-r, len(pairs), len(singles)
    t = 3*a+2*b+c
    e = t-3*w
    assert w >= 12 and 1 <= r and 0 < h < a and c >= e > 0
    assert 2*(b+c) <= t-2
    assert all(2*p >= t+i and 3*p <= 2*t-2 for i, p in enumerate(pairs))
    assert all(3*p >= 2*(t+i)+1 and p < t for i, p in enumerate(singles))
    if b+c > 3*a:
        events['prefix'] += 1
        return ([(i, i+a, i+2*a) for i in range(1, a+1)]
                + [(3*a+i, t-b+i) for i in range(1, b+1)]
                + [(3*a+b+i,) for i in range(1, c+1)])
    assert e < w
    z0, d, x, u = tail_cut(w, e, pairs, singles)
    z, f = z0+d, min(2, d)
    width = max(r, b)
    g, q, l = width-r, width-b, u-x
    if g:
        events['retire'] += 1
    events['d='+str(d)] += 1
    events['long crossings'] += l
    events['short crossings'] += x
    if z0:
        events['late singles'] += 1
    assert d <= min(3, h)
    # Use the last possible long slots among the first three days of the tail.
    jobs = sorted([(3, 0)]*d + [(c-3*w, 1) for c in singles[c-z0:]])
    assert all(i <= end for i, (end, _) in enumerate(jobs, 1))
    last = [3*w+i for i, (_, kind) in enumerate(jobs, 1) if not kind]
    if d and z > 3:
        events['interleave'] += 1
    if d >= 2:
        assert 2*h >= w+1
    # The ordinary columns after the common block are shifted when d >= 2.
    k = max(f+u+q, (w+z-b+1)//2)
    if d >= 2:
        k = max(k, width+2-x, w-h+2-x)
    high = [k+i for i in range(1, x+1)]
    high_set = set(high)
    low = [j for j in range(f+1, w+1) if j not in high_set][:width-x]
    if d >= 2 and not x:
        low[-1] = max(w-h+2, width+2)
    cols = high_set.union(low)
    assert len(cols) == width and max(cols) <= w
    if d <= 1:
        skip = cols | set(range(1, f+1))
        ordinary = [(i, w+i, 2*w+i) for i in range(1, w+1) if i not in skip]
        long = [(w+1, 2*w+2, last[0])] if d else []
        if d:
            assert 2 in cols
    else:
        y = max(cols)
        assert w-h+2 <= y <= w-d+2
        ordinary = [(i, w+i, 2*w+i) for i in range(3, y) if i not in cols]
        long = [(i, w+i+1, 2*w+i+d-1) for i in range(y, w-d+2)]
        long.extend((w+2-d+i, 2*w+3-d+i, last[i]) for i in range(d))
        if u == b:
            events['high singleton'] += 1
    occupied = {t for row in ordinary+long for t in row}
    free = [i for i in range(1, w+1) if i not in occupied]
    early = [tuple(free[3*i:3*i+3]) for i in range(g)]
    triples = early+ordinary+long
    assert len(triples) == a and len(long) <= min(h, a-g)

    ends = [(w+low[i], 2*w+y) for i, y in enumerate(high)]
    for p in low[u+q:]:
        ends.append((w+p, 2*w+(1 if d == 1 and p == 2 else p)))
    assert len(ends) == b-u
    ends.extend((w+y, 3*w+z+1+i) for i, y in enumerate(high))
    ends.extend((w+low[x+i], 3*w+z+x+i+1) for i in range(l))
    busy = {p for row in triples+ends for p in row}
    return triples+ends+[(i,) for i in range(1, t+1) if i not in busy]


def replay(w, r, h, pairs, singles, events, full):
    ds = [w]*(w-r-h)+[w+1]*h+pairs+singles
    counts = [3]*(w-r)+[2]*len(pairs)+[1]*len(singles)
    assert sum(Fraction(1, t) for t in ds) <= 1
    assert ds == sorted(ds)
    try:
        rows = construct(w, r, h, pairs, singles, events)
        audit(rows, ds, counts)
        events['calendars'] += 1
        if full:
            actual, tail = core(ds)
            assert actual == counts
            restore(ds, rows, tail, Counter())
            events['restored'] += 1
    except AssertionError:
        print(w, r, h, pairs, singles)
        raise


def profiles(trials, rng):
    for i in range(trials):
        w = rng.randrange(12, 201)
        r = rng.randint(1, 3*w//4)
        if i%5 == 0:
            r = rng.randint(1, min(10, w//3))
        b = rng.choice([0, r, rng.randint(0, r), 3*r//2, rng.randint(r, 3*r//2)])
        e = rng.randint(1, min(w-1, int(w*b/(2*(w-r)))+3))
        t, c = 3*w+e, 3*r-2*b+e
        if 2*(b+c) > t-2 or t+b > 2*((2*t-2)//3)+1:
            continue
        pairs = [(2*t-2)//3]*b
        singles = [t-1]*c
        h0 = (w-r-1) if i%2 else rng.randint(1, w-r-1)
        budget = r/w+h0/(w*(w+1))
        spent = sum(1/p for p in pairs+singles)
        if spent > budget+1e-12:
            continue
        # Lower whole blocks, while preserving all ranks of omitted visits.
        blocks = [pairs, singles]
        rng.shuffle(blocks)
        for a in blocks:
            if not a:
                continue
            p = pairs is a
            floor = (t+len(a))//2 if p else (2*(t+b+len(a))+1)//3
            cap = a[-1]
            val = min(cap, max(floor, int(len(a)/(budget-spent+len(a)/cap)+1-1e-9)))
            val = rng.choice([val, val, rng.randint(val, cap), cap])
            if not p:
                val = max(val, (2*(t+b+c)+1)//3)
            spent += len(a)*(1/val-1/cap)
            a[:] = [val]*len(a)
        # Split equal lists, preserving the bounds for the prescribed restoration order.
        if i%4:
            for block in blocks:
                for j, p in enumerate(block):
                    if block is pairs:
                        bound, cap = (t+j+1)//2, (2*t-2)//3
                    else:
                        bound = max((2*(t+b+j)+3)//3, (t+b+c+j+1)//2)
                        cap = t-1
                    x = min(cap, max(bound, int(1/max(1e-9, budget-spent+1/p)+1-1e-8)))
                    if j:
                        x = max(x, block[j-1])
                    val = rng.choice([x, max(x, p), rng.randint(x, cap)])
                    block[j] = val
                    spent += 1/val-1/p
        if sum(Fraction(1, p) for p in pairs+singles) <= Fraction(r, w)+Fraction(h0, w*(w+1)):
            yield w, r, h0, pairs, singles


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trials', type=int, default=2000)
    parser.add_argument('--stride', type=int, default=300)
    args = parser.parse_args()
    events = Counter()
    for i, profile in enumerate(profiles(args.trials, Random(78920))):
        replay(*profile, events, i%args.stride == 0)
    print('seeded', dict(sorted(events.items())), flush=True)


if __name__ == '__main__':
    main()
