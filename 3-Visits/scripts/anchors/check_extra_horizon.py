#!/usr/bin/env python3
"""Construct and check mixed cores beyond three times the minimum."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from random import Random

from check_mixed_horizon import density
from check_second_visit_exchange import audit, core, restore


def available(pairs, triples, end):
    taken = {t for row in pairs + triples for t in row}
    assert len(taken) == 2*len(pairs) + 3*len(triples)
    assert all(1 <= t <= end for t in taken)
    return [(t,) for t in range(1, end+1) if t not in taken]


def flexible(w, a, b, e, events):
    p = w-a
    end = 3*w+e
    if b >= p:
        events["opening"] += 1
        g = b-p
        triples = [(3*i+1, 3*i+2, 3*i+3) for i in range(g)]
        triples += [(b+e+i, b+e+w+i, b+e+2*w+i) for i in range(1, w-b+1)]
        pairs = [(w+e+i, 2*w+e+i) for i in range(1, b+1)]
    else:
        events["long triples"] += 1
        q = p-b
        triples = [(i, w+i, 2*w+i) for i in range(p+e+1, w+1)]
        triples += [(w+i, 2*w+i, 3*w+i) for i in range(1, e+1)]
        v = (end+1)//2
        used = {t for row in triples for t in row}
        slots = [t for t in range(v-w+q+1, v+1) if t not in used]
        assert len(slots) >= b
        pairs = [(t, 2*w+e+q+i) for i, t in enumerate(slots[:b], 1)]
    return triples, pairs, available(pairs, triples, end)


def crossing(w, a, b, e, h, events):
    """Use h long triples, then r pairs for the extra dates."""
    r = e-h
    p, s = w-a, (w-h+1)//2
    q = p-b
    end = 3*w+e
    v = (end+1)//2
    assert 0 < r and min(b, p) >= 2*r and 3*p >= 2*b
    last = [(w+h+s+i, 3*w+h+i) for i in range(1, r+1)]
    long = [(w+i, 2*w+i, 3*w+i) for i in range(1, h+1)]
    if q+r > s:
        events["wide window"] += 1
        assert p >= s+r
        triples = [(i, w+i, 2*w+i) for i in range(h+p+1, w+1)] + long
        used = {t for row in triples+last for t in row}
        slots = [t for t in range(v-w+q+1, v+1) if t not in used]
        assert len(slots) >= b-r
        pairs = [(t, 2*w+q+e+i) for i, t in enumerate(slots[:b-r], 1)]
    else:
        low = max((p+1)//2, q+r)
        high = p-low
        assert r <= high <= low <= s
        free = set(range(1, low+1)) | set(range(s+1, s+high+1))
        triples = [(i+h, w+i+h, 2*w+i+h) for i in range(1, w-h+1) if i not in free] + long
        pairs = [(w+h+i, 2*w+h+s+i) for i in range(1, high+1)]
        if b <= p:
            events["low columns"] += 1
            for i in range(q+r+1, low+1):
                pairs.append((h+s+i if i <= high else w+h+i, 2*w+h+i))
        else:
            events["high columns"] += 1
            g = b-p
            assert low == (p+1)//2 and g <= high
            for i in range(1, high+1):
                if i > r or i <= g:
                    pairs.append((h+s+i, 2*w+h+i))
                if r < i <= g:
                    pairs.append((h+i, w+h+s+i))
            if low > high:
                pairs.append((w+h+low, 2*w+h+low))
    pairs += last
    assert len(pairs) == b
    return triples, pairs, available(pairs, triples, end)


def odd_columns(w, ds, events):
    """There are 2g-1 free columns and 3g-1 pairs, with one date after row 3."""
    g = (len(ds)+1)//3
    assert len(ds) == 3*g-1 and 2*g <= w
    q = [2*w-d for d in ds]
    m = (w-1)//2
    assert 0 <= q[-1] <= q[0] <= m
    r = q[1:2*g-1:2]
    h = [max(g-1, d) for d in q[2*g-1:]]
    events["clamped" if q[-1] < g-1 else "average"] += 1
    assert len(h) == g and len(r) == g-1 and sum(r)+sum(h) <= (g-1)*w
    z = [d+1 for d in h[:-1]]
    more = sum(h)-sum(z)
    for i in range(g-1):
        extra = min(more, w-r[i]-z[i])
        assert extra >= 0
        z[i] += extra
        more -= extra
    assert more == 0
    x = [m+1-h[0]]
    for i in range(g-1):
        x.append(x[-1]+z[i]-h[i+1])
    assert x[-1] == m+1
    for i in range(g-1):
        x.append(x[-1]+z[i]-h[i])
    assert 1 <= x[0] and x[-1] <= w and all(i < j for i, j in zip(x, x[1:]))
    pairs = [(w+x[g-1], 3*w+1)]
    for i in range(g-1):
        pairs.extend(((x[i], w+x[g+i]), (w+x[i], 2*w+x[g+i])))
    for i in range(g):
        assert x[g+i-1]-x[i] == h[i]
        pairs.append((x[g+i-1], 2*w+x[i]))
    triples = [(i, w+i, 2*w+i) for i in range(1, w+1) if i not in x]
    return triples, pairs, []


def build(w, e, fast, medium, singles, events):
    t = 3*w+e
    a, b, c = len(fast), len(medium), len(singles)
    p = w-a
    assert t == 3*a+2*b+c and e >= 1
    assert all(d >= w for d in fast)
    assert all(2*d+1 >= t+i for i, d in enumerate(medium, 1))
    assert all((3*d+1)//2 >= t+i for i, d in enumerate(singles, 1))
    h = max(0, e-min(p, b)//2)
    if e <= min(a, w-b) and all(d >= w+i for i, d in enumerate(fast[-e:], 1)):
        parts = flexible(w, a, b, e, events)
    elif h < e and h <= a and c >= e and all(
            d >= w+i for i, d in enumerate(fast[a-h:], 1)):
        events["both"] += h > 0
        parts = crossing(w, a, b, e, h, events)
    elif e == 1 and not c and b:
        assert b <= w and all(d <= 2*w for d in medium)
        parts = odd_columns(w, medium, events)
    else:
        return None
    rows = sum(parts, [])
    audit(rows, fast + medium + singles, [3]*a + [2]*b + [1]*c)
    return rows


def construct(ds, counts, tail, events):
    w, t = ds[0], sum(counts)
    a, b, c = counts.count(3), counts.count(2), counts.count(1)
    rows = build(w, t-3*w, ds[:a], ds[a:a+b], ds[a+b:a+b+c], events)
    if rows is None:
        assert t > 3*w+1
        return False
    rows += [()]*(len(ds)-len(rows))
    restore(ds, rows, tail, Counter())
    return True


def layouts(bound):
    stats = Counter()
    for w in range(2, bound+1):
        for a in range(1, w+1):
            p = w-a
            for e in range(1, w+1):
                t = 3*w+e
                for b in range((3*p+e)//2+1):
                    c = 3*p+e-2*b
                    medium = [(t+i)//2 for i in range(1, b+1)]
                    singles = [(2*(t+i)+1)//3 for i in range(1, c+1)]
                    counts = [3]*a+[2]*b+[1]*c
                    if e <= min(a, w-b):
                        fast = [w]*(a-e) + list(range(w+1, w+e+1))
                        parts = flexible(w, a, b, e, stats)
                        audit(sum(parts, []), fast+medium+singles, counts)
                    if c >= e:
                        for h in range(max(0, e-min(p, b)//2), min(a, e-1)+1):
                            fast = [w]*(a-h) + list(range(w+1, w+h+1))
                            parts = crossing(w, a, b, e, h, stats)
                            audit(sum(parts, []), fast+medium+singles, counts)
    print("layouts", dict(stats), flush=True)


def profiles(bound):
    stats = Counter()
    tests = 0
    for n in range(2, bound+1):
        for tup in combinations_with_replacement(range(2, 3*n+1), n):
            if tup[0] >= n or density(tup) > 1:
                continue
            ds = list(tup)
            counts, tail = core(ds)
            t = sum(counts)
            if t <= 3*ds[0]:
                continue
            ok = construct(ds, counts, tail, stats)
            stats["one day"] += t == 3*ds[0]+1
            stats["larger solved"] += ok and t > 3*ds[0]+1
            stats["two days"] += t == 3*ds[0]+2
            stats["two covered"] += ok and t == 3*ds[0]+2
            tests += 1
    print("profiles", tests, dict(stats), flush=True)


def check_odd(bound, trials):
    stats = Counter()
    for w in range(2, bound+1):
        for g in range(1, w//2+1):
            a = w-2*g+1
            for ds in combinations_with_replacement(range((3*w+2)//2, 2*w+1), 3*g-1):
                if density(ds) + Fraction(a, w) <= 1 or ds[-1] == 2*w:
                    parts = odd_columns(w, ds, stats)
                    audit(sum(parts, []), [w]*a + list(ds), [3]*a + [2]*len(ds))
    print("odd columns", dict(stats), flush=True)
    rng = Random(3617992)
    stats = Counter()
    for _ in range(trials):
        w = rng.randint(2, 240)
        g = rng.randint(1, w//2)
        n = 3*g-1
        a = w-2*g+1
        ds = sorted(rng.randint((3*w+2)//2, 2*w) for _ in range(n))
        if density(ds) + Fraction(a, w) > 1:
            ds[-1] = 2*w
        parts = odd_columns(w, ds, stats)
        audit(sum(parts, []), [w]*a + ds, [3]*a + [2]*n)
    print("seeded odd columns", dict(stats), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=9)
    parser.add_argument("--odd", type=int, default=6)
    parser.add_argument("--tasks", type=int, default=4)
    parser.add_argument("--trials", type=int, default=100)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    layouts(args.width)
    check_odd(args.odd, args.trials)
    profiles(args.tasks)


if __name__ == "__main__":
    main()
