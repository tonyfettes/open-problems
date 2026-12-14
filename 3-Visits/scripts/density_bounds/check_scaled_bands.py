#!/usr/bin/env python3
"""Test the constructive 1-12/a guarantee. See scaled_bands.md."""

import argparse
import math
import random
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "calendars"))
sys.path.insert(0, str(SCRIPTS / "fixed_count"))
from check_cumulative_rows import construct as rows
from check_minimum_minus_two import density
from check_prefix_scale import interleave
from check_upper_deadline import construct as upper, two_period_word
from verify_theorems import verify_schedule


def unit_short(ds):
    """The construction of unit_short_deadlines.md with sorted labels."""
    n = len(ds)
    assert ds[0] == n-1 and ds[-1] >= n+2
    if len(set(ds)) == 2:
        return two_period_word(ds)
    r = ds.count(n-1)
    slow = [i for i in reversed(range(n)) if ds[i] > n]
    tail = list(range(r, n-len(slow)))
    z, *other = slow
    if not other:
        short = list(range(r))
        return [0]+short+tail+short+[z]+tail+short[1:]+[z, z]+tail
    prefix = min(r, ds[z]-n-1)
    first = [0]+list(range(prefix))
    used = prefix
    for j in other:
        end = min(r, used+ds[j]-n)
        first += [j]+list(range(used, end))
        used = end
    assert used == r and (tail or first[-1] >= r)
    word = first+tail
    for step in (1, 2):
        free = iter([z]*step+other)
        moving = {p-step: j for p, j in enumerate(first) if 0 < j < r}
        if step == 1:
            moving[0] = 0
        word.extend(moving[p] if p in moving else next(free) for p in range(len(first)))
        word.extend(tail)
    return word


def band(ds, stats):
    n = len(ds)
    assert density(ds) <= 1
    if ds[0] >= n:
        stats["cyclic"] += 1
        return list(range(n))*3
    assert 7*(n-ds[0]) <= n and 5*(ds[-1]-n) <= ds[0]
    if ds[-1] <= n+1:
        stats["unit long"] += 1
        return upper(ds)
    if ds[0] == n-1:
        stats["unit short"] += 1
        return unit_short(ds)
    word, mode = rows(ds, audit=True)
    stats[mode] += 1
    return word


def part(ds):
    """First band, scaled deadlines and slot fraction, assuming density <= 1."""
    a = ds[0]
    s = F(0)
    for j, d in enumerate(ds):
        u = F(a, d)
        if 13*u < 11 or 7*(s+u) < 6*(j+1):
            break
        s += u
    else:
        j = len(ds)
        u = F(0)
    if 13*u <= 11:
        return [math.ceil(s*d/a) for d in ds[:j]], (s+1)/a, "wide"
    z = 12-13*u
    assert j >= 14 and F(6, 7) < z < 1
    return [int((s+z)*d/a) for d in ds[:j]], (s+z)/a, "close"


def construct(ds, stats):
    """Build all splits iteratively, including when the span is very large."""
    stack = []
    while True:
        a = ds[0]
        assert density(ds)+F(12, a) <= 1
        scaled, r, kind = part(ds)
        word = band(scaled, stats)
        verify_schedule(3, scaled, word)
        m = len(scaled)
        if m == len(ds):
            break
        stats[kind] += 1
        assert 0 < r < 1 and all(x <= r*d for x, d in zip(scaled, ds))
        stack.append((r, word))
        ds = [int((1-r)*d) for d in ds[m:]]
    for r, prefix in reversed(stack):
        word = interleave(r, prefix, word)
    return word


def exhaustive(max_d):
    # This tests the split lemma even if the input does not have the
    # slack to recurse on a nonempty suffix.
    stats = Counter()
    count = 0
    for d in range(1, max_d+1):
        lo = (11*d+12)//13
        for n in range(1, d+1):
            for prefix in combinations_with_replacement(range(lo, d+1), n-1):
                ds = prefix+(d,)
                if density(ds) > 1:
                    continue
                b, r, kind = part(ds)
                assert all(x <= r*y for x, y in zip(b, ds))
                verify_schedule(3, b, band(b, stats))
                if len(b) < len(ds):
                    stats[kind] += 1
                count += 1
    print("band tests", max_d, count, dict(stats), flush=True)


def trials(samples):
    stats = Counter()
    rng = random.Random(382)
    equality = 0

    def check(ds):
        nonlocal equality
        equality += density(ds)+F(12, ds[0]) == 1
        word = construct(ds, stats)
        verify_schedule(3, ds, word)

    for a in range(13, 301):
        check([a]*(a-12))
        # A first group whose running mean crosses 6/7 first.
        if a % 11 == 0:
            check([a]+[13*a//11]*max(0, 13*(a-13)//11))
    check([50, 10**120, 10**500])
    for _ in range(samples):
        a = rng.randint(30, 340)
        d = rng.randrange(a, 13*a//11+1)
        levels = [a, d, 13*a//11, rng.randint(a, 3*a), rng.randint(3*a, 10*a)]
        ds = [a]
        room = F(a-13, a)
        for _ in range(10):
            x = rng.choice(levels)
            k = rng.randint(0, int(room*x))
            ds.extend([x]*k)
            room -= F(k, x)
        ds.extend([a]*int(room*a))
        check(sorted(ds))
    print("seed 382", samples, "plus fixed tests", "equalities", equality, dict(stats))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", type=int, default=20)
    parser.add_argument("--trials", type=int, default=500)
    args = parser.parse_args()
    exhaustive(args.all)
    trials(args.trials)
