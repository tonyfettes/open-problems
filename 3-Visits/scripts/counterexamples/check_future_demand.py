#!/usr/bin/env python3
"""Check the two incompatible horizons and the scaled prefix obstruction."""

import argparse
import random
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "calendars"))
from verify_theorems import verify_schedule

D = [5, 5, 6, 6, 6, 10]
PREFIX = "CDA"
WORD = "AABCDEABCFDEBCDEFF"
Q = {7: [1, 2, 1, 1, 1, 1], 11: [2, 2, 2, 2, 2, 1]}


def copies(word, s):
    return [(ord(c)-65)*s+j for c in word for j in range(s)]


def future(ds, word):
    dates = [[0] for _ in ds]
    for t, i in enumerate(word, 1):
        assert t-dates[i][-1] <= ds[i]
        dates[i].append(t)
        assert len(dates[i]) <= 4
    return [[row[-1]+k*d-len(word) for k in range(1, 5-len(row))]
            for row, d in zip(dates, ds, strict=True)]


def slack(jobs):
    return min((t-rank for rank, t in
                enumerate(sorted(t for group in jobs for t in group), 1)),
               default=0)


def next_step(ds, word):
    jobs = future(ds, word)
    due = sorted(t for group in jobs for t in group)
    assert slack(jobs) >= 0
    tight = [i for i, t in enumerate(due, 1) if t == i]
    for i, group in enumerate(jobs):
        if not group:
            continue
        blocked = False
        for h in tight:
            q = sum(t <= h for t in group)
            blocked |= q < len(group) and q*ds[i] < h
        assert blocked == (slack(future(ds, word+[i])) < 0)


def check(s, b, rng):
    ds = [s*d+b for d in D for _ in range(s)]
    rho = sum(Fraction(s, s*d+b) for d in D)
    assert rho <= 1 and (rho == 1) == (b == 0)
    verify_schedule(3, ds, copies(WORD, s))
    prefix = copies(PREFIX, s)
    jobs = future(ds, prefix)
    assert slack(jobs) >= b
    if s == 1:
        assert sorted(t for group in jobs for t in group) == [
            2, 3, 4, 5, 5, 7, 7, 9, 10, 10, 11, 12, 15, 17, 27]
    eligible = set()
    for old_h, counts in Q.items():
        h = s*old_h+3*b
        actual = [sum(t <= h for t in group) for group in jobs]
        assert 0 <= h-sum(actual) <= 3*b
        for i, group in enumerate(jobs):
            q = counts[i//s]
            assert actual[i] >= q and (b or actual[i] == q)
            if q < len(group) and s+q*ds[i] <= h:
                eligible.add(i)
    assert len(eligible) == len(ds) and s > 18*b
    if b:
        candidates = [j for j, group in enumerate(jobs) for _ in group]
        rng.shuffle(candidates)
        for i in candidates[:b]:
            prefix.append(i)
            assert slack(future(ds, prefix)) >= 0


def main(limit):
    rng = random.Random(382)
    for w in [PREFIX, WORD]:
        for t in range(len(w)+1):
            next_step(D, copies(w[:t], 1))
    for s in range(1, limit+1):
        check(s, 0, rng)
        if s >= 19:
            check(s, (s-1)//18, rng)
    print("scales", limit, "of which also delayed", max(0, limit-18))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-scale", type=int, default=200)
    main(parser.parse_args().max_scale)
