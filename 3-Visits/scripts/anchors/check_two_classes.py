#!/usr/bin/env python3
"""Exact three-visit test and schedule for two arbitrary deadline classes.

A, B are the deadlines, x, y their respective multiplicities. The returned
word has zero-based task IDs with the x shorter tasks first. See
notes/anchors/two_classes.md for both directions of the test.
"""

import argparse
import math
import random
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "calendars"))
from verify_theorems import verify_schedule


def capacity(t, period, quota):
    """Take the first quota positions of every block of length period."""
    q, r = divmod(t, period)
    return q*quota + min(r, quota)


def decision(A, x, B, y):
    """Return the construction and its parameter, or None for infeasibility."""
    assert 1 <= A < B and x >= 1 and y >= 1
    n, Y = x+y, B-y
    if x > A or n > B:
        return None
    if n <= A:
        return "rounds", 0
    if B >= 2*A:
        s, h = Y-2*x, B-2*A
        if s < 0:
            return None
        if s >= x:
            return "separate", 0
        if h >= A or (h and capacity(A-h, h, min(h, 3*s)) < x-s):
            return None
        return "columns", s
    P = min(x, (B-n)//2, (A-x)//2, 2*A-x-n)
    if P < 0:
        return None
    X = x-P
    for ell in range(1, B//math.gcd(A, B)+1):
        if capacity(ell*A, B, Y) < ell*X+3*P:
            return None
    return "periodic", P


def marks(A, X, B, Y):
    """Compute the lower envelope in two passes per residue orbit."""
    V = [min(t, Y) for t in range(B)]
    g = math.gcd(A, B)
    for i in range(g):
        j = i
        for _ in range(2*(B//g)):
            k = (j-A) % B
            V[k] = min(V[k], V[j] + (Y if k > j else 0) - X)
            j = k
    assert V[0] == 0
    V.append(Y)
    assert all(v-u in (0, 1) for u, v in zip(V, V[1:]))
    return [t for t in range(1, B+1) if V[t] > V[t-1]]


def construct(A, x, B, y):
    case = decision(A, x, B, y)
    if case is None:
        return None
    branch, p = case
    if branch == "rounds":
        return list(range(x+y))*3
    if branch == "separate":
        return list(range(x))*3 + list(range(x, x+y))*3

    word = [None]*(3*B+1)
    if branch == "periodic":
        P = p
        residues = marks(A, x-P, B, B-y)
        assert sum(t <= A for t in residues) >= x+2*P
        tags = list(range(P))*3 + list(range(P, x))*3
        for j, tag in enumerate(tags):
            b, i = divmod(j, len(residues))
            word[b*B+residues[i]] = tag
    else:
        s, h = p, B-2*A
        offsets = (i for i in range(1, A-h+1) if not h or (i-1) % h < 3*s)
        for tag in range(s, x):
            t = h + next(offsets)
            for b in range(3):
                word[b*A+t] = tag
        free = (t for t in range(1, 3*A+1) if word[t] is None)
        for tag in list(range(s))*3:
            word[next(free)] = tag
    free = (t for t in range(1, 3*B+1) if word[t] is None)
    for tag in list(range(x, x+y))*3:
        word[next(free)] = tag
    return [tag for tag in word if tag is not None]


def brute(A):
    """Use only legal short triples and a necessary long-window bound.

    Enumerate their unions without requiring them to have any special
    structure. Every upper bound is matched by an explicit schedule.
    """
    triples = [[] for _ in range(3*A+1)]
    for a in range(1, A+1):
        for b in range(a+1, a+A+1):
            for c in range(b+1, b+A+1):
                triples[c].append((1 << (a-1)) | (1 << (b-1)) | (1 << (c-1)))

    @lru_cache(None)
    def valid(mask):
        if not mask:
            return True
        return any(mask & t == t and valid(mask ^ t) for t in triples[mask.bit_length()])

    best = [[0]*(A+1) for _ in range(3*A+1)]
    count = 0
    for mask in range(1, 1 << (3*A)):
        size = mask.bit_count()
        if size % 3 or not valid(mask):
            continue
        count += 1
        for B in range(A+1, 3*A+1):
            window = (1 << B)-1
            g0 = (mask & window).bit_count()
            peak = max(((mask >> t) & window).bit_count()
                       for t in range(min(B, 3*A-B)+1))
            best[B][size//3] = max(best[B][size//3], B-(g0+2*peak+2)//3)

    checks = 0
    for B in range(A+1, 3*A+1):
        for x in range(1, A+1):
            for y in range(1, B-x+2):
                word = construct(A, x, B, y)
                assert (word is not None) == (y <= best[B][x]), (A, x, B, y, best[B][x])
                if word is not None:
                    verify_schedule(3, [A]*x + [B]*y, word)
                checks += 1
    valid.cache_clear()
    print("A", A, "nonempty unions", count, "profiles", checks, flush=True)


def check(cases):
    stats = Counter()
    for A, x, B, y in cases:
        word = construct(A, x, B, y)
        if word is not None:
            verify_schedule(3, [A]*x + [B]*y, word)
            stats[decision(A, x, B, y)[0]] += 1
            if x*B+y*A > A*B:
                stats["above one"] += 1
        else:
            assert x*B+y*A > A*B, (A, x, B, y)
            stats["rejected"] += 1
    print(dict(sorted(stats.items())), flush=True)


def random_cases(trials, seed):
    rng = random.Random(seed)
    for _ in range(trials):
        A = rng.randint(2, 1000)
        B = rng.randint(A+1, 4*A)
        x = rng.randint(1, A)
        y0 = (B*(A-x))//A
        y = rng.choice((max(1, y0), y0+1, rng.randint(max(1, y0), B-x+1)))
        yield A, x, B, y


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--brute", type=int, default=6)
    parser.add_argument("--sweep", type=int, default=15)
    parser.add_argument("--trials", type=int, default=200)
    parser.add_argument("--seed", type=int, default=382)
    args = parser.parse_args()
    assert __debug__, "use Python with assertions enabled"
    for A in range(1, args.brute+1):
        brute(A)
    print("sweep", args.sweep, end=" ")
    check((A, x, B, y) for A in range(1, args.sweep+1)
          for B in range(A+1, 3*A+2) for x in range(1, A+1)
          for y in range(1, B-x+2))
    print("seed", args.seed, "trials", args.trials, end=" ")
    check(random_cases(args.trials, args.seed))


if __name__ == "__main__":
    main()
