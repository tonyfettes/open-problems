#!/usr/bin/env python3
"""Construct the mixed schedules in adjacent_triples.md and replay the dates."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from random import Random

from check_mixed_tail import few, shifted
from check_second_visit_exchange import audit, core, restore


def paths(w, e, v, d, losses, events):
    """One-based step numbers. A path entry (i,p) gives step i column p."""
    g = 3*v + 2*d
    s, m = g+d, e-2*d+1
    assert len(losses) == g + 2*m
    a = [None] + losses[g::2]
    k = (w-e-g)//2
    x = max(s, k+d)
    paths = [[] for _ in range(g)]
    if m <= g:
        events['one'] += 1
        for i in range(1, m+1):
            paths[i-1].append((i, x+i))
        return paths
    b = s+m-(d == 1)
    if sum(Fraction(u, 2*w-u) for u in losses) > Fraction(3*g*(w-b), 5*w+b):
        events['batches'] += 1
        assert m <= 3*g
        z = x
        for i in range(1, m+1):
            j, c = divmod(i-1, g)
            if not c and j:
                z += max(0, a[i]-g)
            paths[c].append((i, z+i))
        return paths

    events['charging'] += 1
    # Mark specials first. An ordinary path skips only previously used columns.
    stop = sum(t > 0 for t in a[1:])
    used = set()
    i = 1
    for j in range(g):
        if i > stop:
            break
        remaining = w-b-losses[j]
        if a[i] > remaining:
            events['special'] += 1
            p = x+j+1
            paths[j].append((i, p))
            used.add(p)
            i += 1
        else:
            while i <= stop and a[i] <= remaining:
                paths[j].append((i, 0))
                remaining -= a[i]
                i += 1
    assert i == stop+1
    for path in paths:
        p = s
        for index, (i, preset) in enumerate(path):
            if preset:
                continue
            p += a[i]
            while p in used:
                p += 1
                events['skips'] += 1
            used.add(p)
            path[index] = i, p

    # Zero steps keep their own key. They may use any remaining column after s.
    for i in range(stop+1, m+1):
        while s+1 in used:
            s += 1
        s += 1
        paths.append([(i, s)])
    return paths


def construct(w, r, h, pairs, events):
    n, b = w-r, len(pairs)
    v, e = 2*r-b, 2*b-3*r
    assert 0 < h < n and e > 0
    assert all(3*w+e+i <= 2*t <= 4*w for i, t in enumerate(pairs))
    assert sorted(pairs) == pairs
    u = [2*w-t for t in pairs]
    charge = sum(Fraction(t, 2*w-t) for t in u)
    assert charge <= v + Fraction(2*h, w+1)
    assert v >= -1
    if r <= 5*v:
        events['old'] += 1
        if 2*(b-2*e) <= w:
            return shifted(w, n, b, 0, e, 0)
        return few(w, n, b, 0, e)
    if v >= 0 and r <= 5*v+3:
        events['one long'] += 1
        if e == 1:
            # A single qualifying triple and b+1 <= w.
            g = b-r
            return ([(3*i+1, 3*i+2, 3*i+3) for i in range(g)]
                    + [(j, w+j, 2*w+j) for j in range(b+2, w+2)]
                    + [(w+1+j, 2*w+1+j) for j in range(1, b+1)])
        return shifted(w, n, b, 0, e, 1)

    d = 1 if 3*h <= w+1 else 2
    events['shift '+str(d)] += 1
    t = v+d
    g = 3*v+2*d
    s, m = 3*t, e-2*d+1
    assert m >= 0 and t > 0
    paid = [(w+1, 2*w+1, 3*w+1)]
    other = [(3*i+1, 3*i+2, 3*i+3) for i in range(t)]
    slots = [None]*b
    y, shift = w+1, 0
    if d == 2:
        paid = [(w, 2*w+1, 3*w+1), (w+1, 2*w+2, 3*w+2)]
        shift = 2 if v == -1 else 0
        j = 0 if shift else b-2
        y = w-u[j]
        slots[j] = (w+y, 3*w+e)
        slots[j+1] = (w+s, 2*w+y)
        assert s < y and w-y+2 <= h
    if v == -1:
        events['surplus'] += 1
        assert d == 2 and g == 1
        chain = []
        prev = s
        for i in range(1, m+1):
            p = prev + max(1, u[2*i+1])
            chain.append((i, p))
            if p >= y:
                events['overlap'] += 1
            prev = p + (p >= y)
        lists = [chain]
    else:
        lists = paths(w, e, v, d, u[:g+2*m], events)
    used = set()
    tails = []
    for j, path in enumerate(lists):
        if len(path) > 1:
            events['multi'] += 1
        key = d+1+j if j < g else path[0][1]
        for i, p in path:
            assert p not in used and s < p <= w-(d == 2)
            assert p < y or v == -1
            used.add(p)
            z = p + (p >= y)
            rank = shift + g+2*i-2
            slots[rank] = (p, 2*w+key)
            tails.append((key, rank+1, w+z))
            key = z
        if j < g:
            slots[shift+j] = (w+2+j, 2*w+key)
    assert len(used) == len(tails) == m
    for i, (_, rank, start) in enumerate(sorted(tails), 1):
        slots[rank] = (start, 3*w+d+i)
    for p in range(s+1, w+1-(d == 2)):
        if p in used:
            continue
        if p >= y:
            paid.append((p, w+p+1, 2*w+p+1))
        else:
            other.append((p, w+p, 2*w+p))
    assert len(other)+len(paid) == n and len(paid) <= h
    return other + paid + slots


def replay(w, r, pairs, h, events, full):
    ds = [w]*(w-r-h) + [w+1]*h + pairs
    counts = [3]*(w-r)+[2]*len(pairs)
    rows = construct(w, r, h, pairs, events)
    audit(rows, ds, counts)
    events['calendars'] += 1
    if full:
        actual, tail = core(ds)
        assert actual == counts
        restore(ds, rows, tail, Counter())
        events['restored'] += 1


def grid(limit, events):
    for w in range(2, limit+1):
        for r in range(1, w-1):
            for b in range(3*r//2+1, 2*r+2):
                t = 3*(w-r)+2*b
                for pairs in combinations_with_replacement(range((t+1)//2, 2*w+1), b):
                    if any(2*p < t+i for i, p in enumerate(pairs)):
                        continue
                    cost = sum(Fraction(1, p) for p in pairs)
                    for h in range(1, w-r):
                        if cost + Fraction(w-r, w) - Fraction(h, w*(w+1)) <= 1:
                            replay(w, r, list(pairs), h, events, True)


def sample(trials, events, stride):
    rng = Random(73223)
    for i in range(trials):
        v = -1 if i%7 == 0 else rng.randrange(24)
        r = rng.randint(max(1, 5*v+4), 20*v+60)
        w = 3*r-3*v-1
        w += rng.randrange([3, w//3+1, 5*w][i%3])
        lo = (w+2)//2 if v < 0 else 1
        h = rng.randint(lo, w-r-1)
        b = 2*r-v
        e = r-2*v
        # Blend equal losses, a decreasing list and a random cutoff.
        stop = b if i%5 else rng.randint(1, b)
        slope = (i//3)%3
        base = sorted((rng.randrange(1, 1001) if slope else 1000
                       for _ in range(stop)), reverse=True) + [0]*(b-stop)
        if slope == 2:
            base = [max(1, a*a//1000) if a else 0 for a in base]
        def losses(scale):
            return [min(a*scale//1000, (w-e-j)//2) for j, a in enumerate(base)]
        # Floating-point proposals are filtered by an exact density test.
        budget = v+Fraction(2*h, w+1)
        left, right = 0, 2*w
        while left < right:
            mid = (left+right+1)//2
            if sum(z/(2*w-z) for z in losses(mid)) <= float(budget):
                left = mid
            else:
                right = mid-1
        while sum(Fraction(z, 2*w-z) for z in losses(left)) > budget:
            left -= 1
        pairs = [2*w-z for z in losses(left)]
        replay(w, r, pairs, h, events, i%stride == 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=9)
    parser.add_argument('--trials', type=int, default=200)
    parser.add_argument('--stride', type=int, default=100)
    args = parser.parse_args()
    # One later-row key crosses the shift in the extra-pair construction.
    regression = Counter()
    replay(330, 14, [528]+[645]*28, 315, regression, True)
    assert regression['overlap'] == 1
    print('crossing', dict(sorted(regression.items())), flush=True)
    for name, run in (('grid', lambda c: grid(args.limit, c)),
                      ('seeded', lambda c: sample(args.trials, c, args.stride))):
        events = Counter()
        run(events)
        print(name, dict(sorted(events.items())), flush=True)


if __name__ == '__main__':
    main()
