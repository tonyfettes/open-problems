#!/usr/bin/env python3
"""Replay the row construction from short_load.md, including multiple retirements."""

import argparse
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from random import Random

from check_single_long import audit


def load(n, ds):
    return sum(Fraction((n-d)*k, d) for d, k in Counter(ds).items() if d < n)


def rows(ds, t, c, events):
    """Sorted deadlines.  Return None if a sufficient condition fails."""
    n = len(ds)
    assert 1 <= c <= t < n
    m, h = n-t, 3*t
    if m < h or any(ds[i] < 3*i+1 for i in range(t)):
        return None
    if any(ds[n-j] < m+h+1-j for j in range(1, h+1)):
        return None
    start = [i for i in range(t) for _ in range(3)]
    if ds[t] >= m:
        events["no movers"] += 1
        return start+list(range(t, n))*3
    a = bisect_left(ds, m)
    b = bisect_left(ds, m+c)
    q = [m-d for d in ds[t:a]]
    r, width = len(q), n-a
    ends = []
    pos = 0
    for i, v in enumerate(q):
        if i % c == 0:
            pos += v
        if h+1+i+pos > ds[t+i]:
            return None
        ends.append(pos)
    reserve = max(q[0], h)
    if pos+reserve > n-b:
        return None
    # The first pos and the last reserve columns both allow c extra days.
    cols = list(range(b, b+pos))+list(range(a, b))+list(range(b+pos, n))
    assert len(cols) == width
    slots = [(step*width+end-step*v, t+i)
             for step in range(3) for i, (end, v) in enumerate(zip(ends, q, strict=True))]
    assert slots == sorted(slots)
    used, letters = 0, cols*3
    word = start
    for stop, label in slots:
        assert used <= stop <= len(letters)
        word.extend(letters[used:stop])
        word.append(label)
        used = stop
    word.extend(letters[used:])
    events["movers"] += 1
    events["full support"] += pos+reserve == n-b
    events["adjacent shifts"] += pos+q[0] == width
    events["nonconstant gaps"] += q[0] > q[-1]
    events["early thirds"] += sum(end < 2*v for end, v in zip(ends, q, strict=True))
    events["several blocks"] += r > c
    return word


def exhaust(limit):
    """Enumerate the short multisets and use the least three end deadlines."""
    events = Counter()
    for n in range(6, limit+1):
        def rec(q, u):
            ds = [n-h for h in q]+[n]*(n-len(q)-2)+[n+1, n+2]
            assert len(ds) == n
            word = rows(ds, 1, 1, events)
            assert word is not None, (ds, u)
            audit(word, ds)
            events["profiles"] += 1
            events["equality"] += u == 1
            events["above density one"] += u > Fraction(1, n+1)+Fraction(2, n+2)
            for h in range(1, q[-1]+1):
                z = u+Fraction(h, n-h)
                if z > 1:
                    break
                rec(q+[h], z)

        for h in range(3, n//2+1):
            rec([h], Fraction(h, n-h))
    return events


def tight(limit):
    """All nonempty mover lists through limit, with minimal support counts."""
    events = Counter()
    for n in range(5, limit+1):
        for t in range(1, (n-1)//4+1):
            m, h = n-t, 3*t
            for c in range(1, t+1):
                def rec(q, end):
                    r = len(q)
                    if r:
                        k = end+max(h, q[0])
                        ds = [m-q[0]]*t+[m-v for v in q]+[m]*(m-r-k)
                        ds += [m+c]*(k-h)+[m+max(c, j) for j in range(1, h+1)]
                        word = rows(ds, t, c, events)
                        assert word is not None, (ds, t, c)
                        audit(word, ds)
                        events["profiles"] += 1
                    for v in range(1, 1+(q[-1] if r else m)):
                        pos = end+(v if r % c == 0 else 0)
                        if h+r+1+pos > m-v or pos+max(h, q[0] if r else v) > m-r-1:
                            break
                        rec(q+[v], pos)

                rec([], 0)
    return events


def samples(trials):
    events = Counter()
    rng = Random(76184)
    for _ in range(trials):
        c = rng.randint(1, 20)
        t = 3*c
        n = rng.randint(15*c, 100*c)
        # Use up the load in batches, often very close to the threshold.
        ds = []
        remaining = Fraction(c)
        while remaining and len(ds) < n-3*t:
            k = rng.choice([1, t, rng.randint(t+1, n//2), n])
            k = min(k, n-3*t-len(ds))
            qmax = n*remaining//(remaining+k)
            if not qmax:
                break
            q = rng.choice([qmax, rng.randint(1, qmax), min(qmax, t+1)])
            ds.extend([n-q]*k)
            remaining -= Fraction(q*k, n-q)
        ds.extend([n]*(n-3*t-len(ds)))
        ds.extend(n-t+i+rng.randint(0, 3) for i in range(1, 3*t+1))
        # Some of the end labels are short relative to n. Relax them if needed.
        if load(n, ds) > c:
            ds[-3*t:] = [max(n, d) for d in ds[-3*t:]]
        ds.sort()
        u = load(n, ds)
        assert u <= c
        word = rows(ds, t, c, events)
        assert word is not None, ds
        audit(word, ds)
        events["profiles"] += 1
        events["above one unit"] += u > 1
    return events


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=22)
    parser.add_argument("--tight", type=int, default=16)
    parser.add_argument("--trials", type=int, default=200)
    args = parser.parse_args()
    print("exhaustive", dict(sorted(exhaust(args.limit).items())), flush=True)
    print("tight", dict(sorted(tight(args.tight).items())), flush=True)
    print("sampled", dict(sorted(samples(args.trials).items())))


if __name__ == "__main__":
    main()
