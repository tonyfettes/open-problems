#!/usr/bin/env python3
"""Regression tests for the partial second round and the large-offset cut."""

import argparse
import math
import random
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement

from check_offset_packet import density, verify


def readers():
    """Exercise the independent reader on a complete short stream and corruptions."""
    from pathlib import Path
    import subprocess
    import sys

    valid = "-\nw ABCADBACBDCD\nw AABABDCDCBDC\n"
    reader = Path(__file__).with_name("verify_offset.py")

    def result(lines):
        return subprocess.run([sys.executable, "-B", reader, "4"], text=True,
                              input=lines, capture_output=True)

    ok = result(valid)
    assert not ok.returncode and ok.stdout.endswith("scheduled 3 1 2\n")
    for bad in [valid[:-3], valid+"-\n", valid.replace("ABCADBACBDCD", "ABCDABCDABCD"),
                valid.replace("ABCADBACBDCD", "AABABDCDCBDC"), valid.replace("ABC", "ABX"),
                valid.replace("w ABCADBACBDCD", "-"), valid.replace("w ABCADBACBDCD", "s 0 3"),
                valid.replace("w AABABDCDCBDC", "s 2 7")]:
        assert bad != valid and result(bad).returncode, bad
    print("short stream and eight corruptions checked", flush=True)


def partial(ds, c, r):
    """Two visits to the shortest r, and one to every other label."""
    p = {}
    records = []
    t = ds[-1]+1
    for i in reversed(range(r)):
        t = min(t-1, ds[i])
        assert t > c
        p[t] = i
        records.append((t+ds[i], i))
    records += [(ds[i], i) for i in range(r, len(ds))]
    t = c
    for due, i in sorted(records):
        t += 1
        while t in p:
            t += 1
        assert t <= due
        p[t] = i
    seq = [p[t] for t in sorted(p)]
    visits = [[0] for _ in ds]
    for t, i in enumerate(seq, c+1):
        assert t-visits[i][-1] <= ds[i]
        visits[i].append(t)
    assert all(len(v) == 2+(i < r) for i, v in enumerate(visits))
    return seq


def complete(ds, c, r, seq, counts):
    n, a = len(ds), ds[0]
    s = n+r-a
    seq = list(seq)
    before = set()
    move = []
    for j, i in enumerate(seq[:max(0, s)]):
        if i in before:
            move.append(j)
        before.add(i)
    targets = [j for j in range(max(0, s), min(len(seq), a)) if seq[j] >= r]
    assert len(move) <= len(targets)
    for j, k in zip(move, targets):
        seq[j], seq[k] = seq[k], seq[j]
    counts["second visits moved"] += len(move)
    seen = set()
    finish = []
    long = []
    for i in seq:
        if i >= r:
            long.append(i)
        elif i in seen:
            finish.append(i)
        seen.add(i)
    word = seq+finish+long+long
    verify(ds, c, word)
    counts["completed"] += 1
    counts["equality n+3r"] += n+3*r == 2*a


def exhaustive(limit):
    counts = Counter()
    for n in range(2, limit+1):
        for c in range(limit+1):
            for ds in combinations_with_replacement(range(c+1, 2*limit+1), n):
                if any(d < c+i for i, d in enumerate(ds, 1)):
                    continue
                a = ds[0]
                if density(ds)+F(c, 2*a) > 1:
                    continue
                counts["lists"] += 1
                for r in range(1, min(n, a//2)+1):
                    seq = partial(ds, c, r)
                    counts["partial"] += 1
                    if n > a and n+3*r <= 2*a and ds[r] >= n+2*r:
                        complete(ds, c, r, seq, counts)
    print("small", dict(counts), flush=True)


def large(ds, c, counts):
    """Find an actual cut, without assuming that any given word is infeasible."""
    a, n = ds[0], len(ds)
    assert c < a and 40*c >= 39*a
    assert all(d >= c+i for i, d in enumerate(ds, 1))
    rho = density(ds)
    assert rho+F(c, 2*a) <= 1
    assert a < n and ds[-1] < c+3*n-2
    s = a-c
    K = (3*s+1)//2

    def packet(i):
        D = c+i
        assert i < a <= D
        assert density(ds[i:]) <= F(a-i, D+a)

    if 11*ds[K-1] <= 12*a:
        packet(K)
        counts["first packet"] += 1
        return
    p = sum(11*d <= 12*a for d in ds)
    assert 0 < p < K
    assert density(ds[p:])+F(c+3*p, 2*ds[p]) <= 1
    i = next((i for i in range(p+1, n+1) if ds[i-1] < c+2*p+i), None)
    if i is None:
        counts["concatenation"] += 1
    elif 3*i <= 2*a:
        packet(i)
        counts["second packet"] += 1
    else:
        r = next(r for r in range(1, n) if n+3*r <= 2*a and ds[r] >= n+2*r)
        seq = partial(ds, c, r)
        complete(ds, c, r, seq, counts)


def seeded(trials):
    counts = Counter()
    rng = random.Random(382)
    for i in range(trials):
        a = rng.randint(80, 700)
        s = rng.randint(1, a//40)
        c = a-s
        n = a+rng.randint(1, a//8)
        p = rng.randint(1, (3*s+1)//2-1)
        ds = [max(a, c+i) for i in range(1, p+1)]
        choice = i % 4
        if choice == 0:
            ds += [a+max(p, s)]*s
        if choice == 2:
            k = rng.randint(a//5, a//2)
            ds += [c+k+p]*(k-p)
        if choice == 3:
            k = rng.randint((2*a+2)//3, a+s)
            n = k+1 if k >= n else n
            ds += [c+k+p]*(k-p)
        cost = (1-F(c, 2*a)-density(ds))
        if cost <= 0:
            continue
        D = max(ds[-1], c+n+2*p, math.ceil((n-len(ds))/cost))
        if D > c+3*n-3:
            continue
        ds += [D]*(n-len(ds))
        large(ds, c, counts)
    print("large", dict(counts), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=7)
    parser.add_argument("--trials", type=int, default=5000)
    args = parser.parse_args()
    readers()
    exhaustive(args.limit)
    seeded(args.trials)
