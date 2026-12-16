#!/usr/bin/env python3
"""Construct and replay the 499/500 to 151/100 band in near_minimum.md."""

import argparse
from bisect import bisect_left
from collections import Counter
from itertools import accumulate
from random import Random

from check_extra_opening import normalized_word, verify_schedule
from check_minimum_minus_two import density


def permutations(labels, allowance):
    """Cumulative insertion with no first-date limits inside this interval."""
    short = sorted((i for i in labels if allowance(i) < 0), key=allowance)
    if not short:
        return [labels[:], labels[:], labels[:]]
    cols = sorted((i for i in labels if allowance(i) >= 0), key=allowance, reverse=True)
    q = -allowance(short[0])
    cap = list(accumulate(map(allowance, cols), initial=0))
    assert len(cols) >= 2*q and allowance(cols[2*q-1]) > 0
    target = cap[2*q-1]-q+1
    ends = []
    for i in short:
        target -= allowance(i)
        end = bisect_left(cap, target)
        assert 2*q <= end <= len(cols)
        ends.append(end)
    rows = []
    for step in range(3):
        row, pos = [], 0
        for i, end in zip(short, ends, strict=True):
            nxt = end + step*allowance(i)
            assert pos <= nxt
            row.extend(cols[pos:nxt])
            row.append(i)
            pos = nxt
        rows.append(row+cols[pos:])
    return rows


def opening(s):
    return [i for i in range(s) for _ in range(3)]


def positive(ds, u, m, t, r, k, long_source):
    n, h = len(ds), len(ds)-t
    z = 3*k-r
    j = z if long_source else 0
    s = t-j+k
    start = opening(s)
    late = list(range(m, n-3*j))
    end = list(range(m-(z-j), m))
    assert all(ds[i] >= h-k+l for l, i in enumerate(end, 1))
    assert all(2*ds[i] >= 3*h+4*k for i in range(n-3*j, n))
    labels = list(range(s, m-len(end)))
    lower_len = h//2 - len(start)
    if k == u-t:
        rows = [labels[:], labels[:], labels[:]]
    else:
        def bound(i):
            return min(ds[i]-h, 2*k+1)+k

        guard = labels[-u:]
        labels = labels[:-u]
        assert min(map(bound, guard)) >= 0
        assert 10*sum(map(bound, labels)) > k*h
        if j:
            a, b = [], []
            length = len(labels)
            for x, i in enumerate(labels):
                dst = a if (x+1)*lower_len//length > x*lower_len//length else b
                dst.append(i)
            assert len(a) == lower_len
            assert min(sum(map(bound, a)), sum(map(bound, b))) >= 8*u*k
            left, right = permutations(a, bound), permutations(b, bound)
            rows = [left[l]+right[l]+guard for l in range(3)]
        else:
            rows = [row+guard for row in permutations(labels, bound)]
    word = start
    if j:
        a, b, c = (list(range(base, base+j)) for base in (n-3*j, n-2*j, n-j))
        for row, low, high in zip(rows, [a, c, b], [b, a, c], strict=True):
            word.extend(row[:lower_len]+low+row[lower_len:]+high+late)
        word.extend(range(n-3*j, n))
    else:
        for row in rows:
            word.extend(row+end+late)
    return word


def single(ds, m, t):
    n, h = len(ds), len(ds)-t
    last = n-1
    short = list(range(t, bisect_left(ds, h)))
    assert 3*t+1+sum(h-d for d in ds[:m]) <= ds[last]-h
    if not short:
        return opening(t)+(list(range(t, m))+[last]+list(range(m, last)))*3
    cols = list(accumulate((h-ds[i] for i in short), initial=1))
    word = opening(t)
    for placed in ([short[0]]+short, short+[last], short[1:]+[last, last]):
        fixed = dict(zip(cols, placed, strict=True))
        rest = iter(range(short[-1]+1, m))
        word.extend(fixed[x] if x in fixed else next(rest) for x in range(1, h-3*t+1))
        word.extend(range(m, last))
    return word


def staggered(ds, u, m, t, events):
    n, h = len(ds), len(ds)-t
    guard = list(range(m-u, m))
    assert ds[guard[0]] >= h
    labels = list(range(t, m-u))

    def bound(i):
        return min(1, ds[i]-h)

    if 50*sum(bound(i) for i in range(m)) >= h:
        events['ordinary net'] += 1
        word = opening(t)
        for row in permutations(labels, bound):
            word.extend(row+guard+list(range(m, n)))
        return word
    assert 3*ds[-3] >= 4*h
    events['staggered'] += 1
    size = h//5
    net = sum(bound(i)+1 for i in labels[:size])
    shifts = 0
    while net < 4*u:
        i, j = shifts, len(labels)-1-shifts
        assert i < size <= j
        net += bound(labels[j])-bound(labels[i])
        labels[i], labels[j] = labels[j], labels[i]
        shifts += 1
    if shifts:
        events['prefix swaps'] += 1
    left = permutations(labels[:size], lambda i: bound(i)+1)
    right = permutations(labels[size:], bound)
    word = opening(t)
    cuts = [(), (0, size, h//4), (3*h//10, 9*h//20, h//2)]
    for l, positions in enumerate(cuts):
        row = left[l]+right[l]+guard
        for i, j in enumerate(positions):
            row.insert(j+i, n-3+i)
        word.extend(row+list(range(m, n-3)))
    return word + list(range(n-3, n))


def construct(ds, events):
    assert ds == sorted(ds) and density(ds) <= 1
    n = len(ds)
    assert 500*ds[0] >= 499*n and 100*ds[-1] <= 151*n
    u = n-ds[0]
    if u <= 0:
        events['identical'] += 1
        return list(range(n))*3
    m = bisect_left(ds, n+3*u)
    q = n-m
    if q >= 3*u:
        events['many long'] += 1
        return opening(u)+list(range(u, n))*3
    if not q:
        events['ratio'] += 1
        return normalized_word(ds, Counter())
    t, r = divmod(q, 3)
    h = n-t
    for k in range(u-t, 0, -1):
        if ds[m-3*k] >= h+2*k:
            events['ordinary source'] += 1
            return positive(ds, u, m, t, r, k, False)
        if 9*k <= q and 2*ds[-9*k] >= 3*h+4*k:
            events['long source'] += 1
            return positive(ds, u, m, t, r, k, True)
    assert 100*sum(min(1, d-h) for d in ds[:m])*3 >= -100*r*h-27*h
    if all(ds[m-3+r+i] >= h+i for i in range(3-r)):
        events[f'endpoint {r}'] += 1
        return positive(ds, u, m, t, r, 1, False)
    if r == 1:
        events['one residual'] += 1
        return single(ds, m, t)
    assert r == 0
    return staggered(ds, u, m, t, events)


def examples():
    yield [1]
    yield [7485]+[7500]*7454+[11250]*45
    yield [1997]+[2000]*1996+[2008]*3  # no label reaches n+3u
    yield [1997]+[1999]*400+[2000]*1597+[3000]*2
    yield [1997]+[2000]*1998+[3000]
    yield [1997]+[2001]*1996+[2500]*3
    yield [1997]+[1999]*1499+[2000]*497+[2700]*3
    yield [1997]+[1999]*1994+[2000, 2001]+[3010]*3
    yield [1997]+[1999]*1995+[3010]*4
    yield [1997]+[1999]*1996+[3010]*3
    yield [1997]+[1998]*400+[1999]*1190+[2000]*406+[3010]*3
    yield [5990]*2+[5996]*1300+[5997]*3389+[5998]*1300+[9040]*9
    yield [5990]*2+[5997]*5989+[9040]*9


def sample(rng):
    u = rng.randint(1, 12)
    n = 500*u + rng.randint(0, 40)
    q = rng.randint(1, 3*u-1)
    h = n-q//3
    cutoff = rng.choice([n+3*u, (3*h+1)//2, 151*n//100])
    tail = [rng.randint(cutoff, 151*n//100) for _ in range(q)]
    lo, hi = rng.randint(n-u, h), rng.randint(h, h+min(2*u, 6))
    if rng.randrange(3) == 0:
        lo, hi = max(n-u, h-1), h+1
    a = rng.randrange(n-q)
    b = rng.randrange(n-q-a)
    return sorted([n-u]+[lo]*a+[h]*b+[hi]*(n-q-1-a-b)+tail)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trials', type=int, default=100)
    args = parser.parse_args()
    if not __debug__:
        parser.error("use assertions")
    events = Counter()
    for ds in examples():
        assert density(ds) <= 1, (len(ds), Counter(ds))
        verify_schedule(3, ds, construct(ds, events))
    rng = Random(702)
    checked = 0
    for _ in range(args.trials):
        ds = sample(rng)
        if density(ds) <= 1:
            verify_schedule(3, ds, construct(ds, events))
            checked += 1
    print('eligible random cases', checked, '/', args.trials)
    print(dict(sorted(events.items())))


if __name__ == '__main__':
    main()
