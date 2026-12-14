#!/usr/bin/env python3
"""Regression tests for the verifier and the two calendar lifts.

Run with assertions enabled. Optional standard input is a proposed tree
stream, from which only the new words are used in the constructive test.
"""

import argparse
import math
import random
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path

import verify_prefix_scale as reader

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "calendars"))
from verify_theorems import verify_schedule


def rejects(f):
    try:
        f()
    except (ValueError, StopIteration):
        return
    raise AssertionError("incorrect certificate accepted")


def test_reader():
    for word in ["AABA", "AABAAA", "AXABAB", "AABBBC"]:
        rejects(lambda: reader.need(word, 2))
    assert reader.need("AAABBB", 2) == [1, 4]
    assert reader.need("BABABA", 2) == [2, 2]

    def small(lines, num=9, den=10, scaled=False):
        return reader.verify(2, num, den, scaled, iter(lines))

    assert small(["w ABABAB"]) == (1, 0, 1, 1)
    assert small(["s 0 1", "-", "w ABABAB"]) == (3, 1, 1, 1)
    assert small(["s 1 2", "w ABABAB", "r 0"]) == (3, 0, 2, 1)
    for bad in [[], ["-"], ["r 0"], ["w AABBBA"], ["s -1 0"],
                ["s 1 3"], ["s 0 1", "-"], ["s 1 2", "w ABABAB", "r -1"],
                ["s 1 2", "w ABABAB", "-"], ["x"]]:
        rejects(lambda: small(bad))
    # Upper corner (3,3) is included at ordinary density 2/3.
    rejects(lambda: small(["-"], 2, 3))
    # Shifted test at c=2/5 excludes the same upper corner at equality.
    assert small(["-"], 2, 5, True) == (1, 1, 0, 0)
    rejects(lambda: small(["-"], 401, 1000, True))
    fixed = ["s 0 1", "e", "w ABABAB"]
    assert reader.verify(2, 4, 3, False, iter(fixed), fixed=True) == (3, 0, 1, 1)
    rejects(lambda: small(fixed, 4, 3))
    rejects(lambda: reader.verify(2, 4, 3, False, iter(["e"]), fixed=True))
    rejects(lambda: reader.verify(2, 5, 3, False, iter(fixed), fixed=True))
    for n in range(3, 41):
        c = F(n*n*(n+2)+2, n*(n+1)*(n+3))
        assert F(1, n)+F(n-2, n+1)+(1-c)/(n+2) == c
    print("reader tests passed")


def library(stream):
    table = {}
    for line in stream:
        if line.startswith("w "):
            word = [ord(x)-ord("A") for x in line[2:].strip()]
            n = len(word)//3
            visits = [[0] for _ in range(n)]
            for t, i in enumerate(word, 1):
                visits[i].append(t)
            gaps = [max(b-a for a, b in zip(row, row[1:])) for row in visits]
            order = sorted(range(n), key=gaps.__getitem__)
            rank = {j: k for k, j in enumerate(order)}
            req = bytes(sorted(gaps))
            relabelled = bytes(rank[j] for j in word)
            verify_schedule(3, req, relabelled)
            table.setdefault(n, []).append((req, relabelled))
    return table


def density(ds):
    return sum(F(1, d) for d in ds)


def interleave(r, left, right):
    # Place virtual date h at the actual date of slot h. Sorting these
    # events skips all idle time, even for very large input deadlines.
    a, b = r.numerator, r.denominator
    events = [((t*b+a-1)//a, j) for t, j in enumerate(left, 1)]
    events.extend((t*b//(b-a)+1, j+len(left)//3)
                  for t, j in enumerate(right))
    events.sort()
    assert all(x[0] < y[0] for x, y in zip(events, events[1:]))
    return [j for _, j in events]


def construct(ds, N, c, table, counts):
    """Sorted input. Test only the two prefix cuts used in the proof."""
    n = len(ds)
    if n == 1:
        return [0]*3
    if n <= N:
        if ds[-1] >= 3*n-2:
            counts["append"] += 1
            return construct(ds[:-1], N, c, table, counts)+[n-1]*3
        counts["base"] += 1
        return lookup(ds, table)

    for j in (N-1, N):
        R = density(ds[:j])
        if R*ds[j] >= 3*c*j:
            counts["concatenate"] += 1
            first = construct(ds[:j], N, c, table, counts)
            rest = [d-3*j for d in ds[j:]]
            assert rest[0] > 0 and density(rest) <= c
            tail = construct(rest, N, c, table, counts)
            return first+[i+j for i in tail]

    counts["scale"] += 1
    r = R/c-F(1, ds[N])
    b = [int(r*d) for d in ds[:N]]
    assert 1 <= b[0] <= b[-1] <= 3*N-3
    assert density([d+1 for d in b[:-1]])+(1-c)/(b[-1]+1) < c
    if density(b) > 1:
        counts["scaled above one"] += 1
    f = [int((1-r)*d) for d in ds[N:]]
    assert f[0] > 0 and density(f) <= c
    return interleave(r, lookup(b, table), construct(f, N, c, table, counts))


def lookup(ds, table):
    for req, word in table[len(ds)]:
        if all(g <= d for g, d in zip(req, ds)):
            return list(word)
    raise ValueError(("word library misses input", ds))


def test_schedules(N, c, stream, trials):
    table = library(stream)
    counts = Counter()
    rng = random.Random(382)

    def run(ds):
        assert density(ds) <= c
        word = construct(ds, N, c, table, counts)
        verify_schedule(3, ds, word)
        counts["inputs"] += 1

    for n in range(1, 6):
        for ds in combinations_with_replacement(range(1, 3*n+1), n):
            if density(ds) <= c:
                run(ds)

    run([math.ceil(2*N/c)]*(2*N))
    run([3*N]*N+[10**50]*N)
    run([3*N]*(N-1)+[10**50]*N)
    if c.denominator < 500:
        run([c.denominator]*c.numerator)
    for _ in range(trials):
        size = rng.randint(2, 5*N)
        raw = sorted(rng.randint(2*size, 7*size) for _ in range(size))
        scale = density(raw)/c
        run([math.ceil(d*scale) for d in raw])
    assert counts["scale"] and counts["concatenate"]
    print("constructed", dict(sorted(counts.items())))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tree", type=int, nargs=3, metavar=("N", "NUM", "DEN"))
    parser.add_argument("--trials", type=int, default=100)
    args = parser.parse_args()
    test_reader()
    if args.tree:
        n, a, b = args.tree
        test_schedules(n, F(a, b), sys.stdin, args.trials)
