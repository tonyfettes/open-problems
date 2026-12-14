#!/usr/bin/env python3
"""Replay the three visits after lifting the repository's two-visit solver."""

import argparse
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]/"2-Visits"/"scripts"))
from density_schedule import schedule  # noqa: E402


def lift(D, r, ds, stats):
    """Return the full word on D-r labels of period D and slow labels ds."""
    assert 0 < r and D >= 7*r and tuple(sorted(ds)) == ds
    assert all(d >= 2*D for d in ds) and sum(F(D, d) for d in ds) <= r
    c = D-r
    k = len(ds)
    while k and ds[k-1] >= 3*(c+k)-2:
        k -= 1
    restore = [i for i in range(c+k, c+len(ds)) for _ in range(3)]
    stats["append"] += bool(restore)

    if k <= 2*r:
        stats["at most twice"] += 1
        word = list(range(c))
        # Extend to exactly 2r labels at 2D, then discard dummy dates.
        for row in range(1, 3):
            word.extend(range(c+(row-1)*r, c+row*r))
            word.extend(range(c))
        word.extend(range(c, c+r))
        word.extend(range(c+r, c+2*r))
        word.extend(range(c, c+2*r))
        return [i for i in word if i < c+k]+restore

    m = k-2*r
    W = 2*m
    outer = ds[r:k]
    assert 2*m < 5*r and 2*outer[-1] < 9*D
    assert sum(F(D, d-D) for d in outer) <= r
    periods = [D]*c+[d-D for d in outer]
    word = schedule(periods)
    compressed = [i if i < c else i+r for i in word]
    assert len(compressed) == 2*(D+m)
    assert sum(i >= D for i in compressed[:D+W]) <= r

    where = [[] for _ in range(c+k)]
    for day, job in enumerate(compressed, 1):
        where[job].append(day)
    for i in range(D, c+k):
        x, y = where[i]
        assert y > D and max(x, y-x) <= ds[i-c]-D

    # Sorting the two dates separately preserves their matched
    # difference bounds. Choose the earliest increasing middle columns.
    first = sorted(x for x, _ in where[:c])
    last = sorted(y for _, y in where[:c])
    stats["few doubles"] += last[W-1] > D
    stats["long tail"] += 3*(c+k) > 4*D
    middle = [None]*D
    for i, (x, y) in enumerate(zip(first, last)):
        p = max(i+1, y-D)
        assert 1 <= p <= x <= D and 0 < y-x <= D
        assert middle[p-1] is None
        compressed[x-1] = compressed[y-1] = middle[p-1] = i

    vacant = [i for i, job in enumerate(middle) if job is None]
    assert len(vacant) == r and vacant[0] >= W
    for i, p in enumerate(vacant):
        middle[p] = c+i
    result = compressed[:D]+middle+compressed[D:]+[middle[p] for p in vacant]
    result.extend(range(D, c+k))
    result.extend(range(c, D))
    return result+restore


def replay(D, r, ds, stats):
    try:
        periods = (D,)*(D-r)+ds
        word = lift(D, r, ds, stats)
        last = [0]*len(periods)
        count = [0]*len(periods)
        for day, task in enumerate(word, 1):
            assert 0 <= task < len(periods)
            assert 0 < day-last[task] <= periods[task], (day, task, last[task])
            count[task] += 1
            last[task] = day
        assert count == [3]*len(periods)
        stats["calendars"] += 1
    except Exception:
        print("failed D, r, ds", D, r, ds)
        raise


def boundaries(limit, stats):
    for r in range(1, limit+1):
        for D in (7*r, 7*r+1):
            for k in (0, r+1, 2*r, 2*r+1, 2*r+r//3, 3*r):
                d = max(2*D, -(-D*k//r))
                replay(D, r, (d,)*k, stats)
            # Many minimum middle jobs and a dense block of outer jobs.
            for h in (r//3, 3*r//4, r):
                for m in (1, max(1, r//4), r//2):
                    k = 2*r+m
                    d = -(-2*D*(k-h)//(2*r-h))
                    replay(D, r, (2*D,)*h+(d,)*(k-h), stats)
            # A double/triple split reaches density one.
            for m in sorted({1, max(1, r//4), max(1, r//2)}):
                replay(D, r, (2*D,)*(2*r-2*m)+(3*D,)*(3*m), stats)
            # The largest surviving count can be close to 9r/2.
            for k in (4*r, (9*r-1)//2):
                d = -(-D*k//r)
                replay(D, r, (d,)*k, stats)
            # A large initial block after compression and a long
            # appendable tail. The extra day pays for both tail labels.
            d = 2*D+(D+r-1)//r+1
            replay(D, r, (d,)*(2*r+1)+(1000*D, 2000*D), stats)


def trials(count, stats):
    rng = Random(9630)
    for _ in range(count):
        r = rng.randint(1, 44)
        D = 7*r+rng.randrange(2*r+1)
        k = rng.randint(2*r, (9*r-1)//2)
        cap = 3*(D-r+k)-3
        if F(D*k, cap) > r:
            cap = -(-D*k//r)
        ds = [cap]*k
        room = r-F(D*k, cap)
        for i in range(k):
            available = room+F(D, cap)
            lo = max(2*D, -(-D*available.denominator//available.numerator))
            d = rng.choice((lo, cap, rng.randint(lo, cap),
                            min(cap, lo+rng.randrange(2*r+1))))
            ds[i] = d
            room = available-F(D, d)
        replay(D, r, tuple(sorted(ds)), stats)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=20)
    parser.add_argument("--trials", type=int, default=1000)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("run without -O")
    for name, function, count in (("boundary", boundaries, args.limit),
                                  ("random", trials, args.trials)):
        stats = Counter()
        function(count, stats)
        print(name, dict(stats), flush=True)


if __name__ == "__main__":
    main()
