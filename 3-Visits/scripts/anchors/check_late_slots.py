#!/usr/bin/env python3
"""Construct the calendars of late_slots.md and test the residual lifting."""

import argparse
import sys
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "calendars"))
from verify_theorems import verify_schedule


def density(ds):
    return sum((Fraction(count, d) for d, count in Counter(ds).items()), Fraction())


def rank(ds):
    return max((i for i, d in enumerate(ds, 1) if 2*d + 2 < 2*len(ds) + i), default=0)


def late_dates(ds, r, length):
    stop = length + 1
    occupied = set()
    for d in reversed(ds[r:]):
        stop = min(stop - 1, d)
        occupied.add(stop)
    free = [t for t in range(1, length + 1) if t not in occupied]
    assert len(free) == 3*r
    return free[stop - 1:]


def reduce_instance(ds, r, counts, audit=False):
    """Return tightened deadlines, a partial word and the empty positions."""
    n = len(ds)
    length = n + 2*r
    assert ds == sorted(ds) and density(ds) <= 1 and r == rank(ds) and 3*r + 4 <= n
    late = late_dates(ds, r, length)
    q = len(late)
    assert q == max(0, max(i + 2*r - ds[i-1] for i in range(r+1, n+1)))
    if not q:
        counts["prefix"] += 1
        return ds[:r], [None]*(3*r) + list(range(r, n))*3, list(range(3*r))
    D = late[0] - 1
    B = 3*r - q
    assert 2*q <= r-2 and D >= 2*n - 2*r + q - 2
    assert D >= 9*q and 3*D - 2*length > 6*q and 4*D - 3*length > 6*q
    assert D > ds[r-1] and D * density(ds[:r]) <= B
    counts["holes in late dates"] += late[-1] - late[0] + 1 > q

    jobs = sorted((min(k*d, length), d, i, k) for i, d in enumerate(ds[:r]) for k in (1, 2, 3))
    word = [None]*(length+1)
    early = {2: [], 3: []}
    selected = set()
    for j, ((due, d, i, k), t) in enumerate(zip(jobs[-q:], late, strict=True)):
        assert due >= t and k >= 2
        if audit:
            assert bisect_right(ds, t-1, lo=r) - r == t - 1 - (B+j)
        word[t] = i
        if i not in selected:
            early[k].append((t, i))
            selected.add(i)
    m = len(selected)
    f = r - m
    assert selected == set(range(f, r))
    assert len(early[2]) + len(early[3]) == m and len(early[2])*2 + len(early[3]) == q
    assert len(early[3]) <= 1 or 2*ds[early[3][-1][1]] < length
    counts["two late visits"] += bool(early[2])
    counts["one late visit"] += bool(early[3])
    counts["both groups"] += bool(early[2] and early[3])
    counts["tied fast deadline"] += len(set(ds[:r])) < r

    for k, group in early.items():
        s = len(group)
        p = D//k + 1 - s
        for j, (t, i) in enumerate(group):
            if audit:
                for u, (other, h) in enumerate(group[:j+1]):
                    assert other + j-u <= (k-1)*ds[h] + ds[i]
            e = min(ds[i], (length+k-1)//k)
            p = max(p+1, t-(k-1)*e)
            assert p <= ds[i] and (p+s)*k > D and (p-s)*k < length
            for h in range(k-1):
                pos = p + h*e
                assert 1 <= pos <= D and word[pos] is None
                word[pos] = i

    H = (D//3 + 1 - m)//3
    cap = (length+2)//3
    assert 9*H >= 4*r+q-3*m > 0 and cap-m >= 2*H

    def shrink(d):
        return max(min(d, H), min(d, cap)-m, d-2*m)

    small = [shrink(d) for d in ds[:f]]
    assert all(H*d <= (H+m)*e for d, e in zip(ds[:f], small, strict=True))
    assert density(ds[:f]) <= Fraction(15*r-2*q-11*m, 5*(4*r+q))
    assert density(small) < Fraction(19, 20)
    holes = [t for t in range(1, length+1) if word[t] is None][:3*f]
    assert holes[-1] <= B and holes[min(3*H, len(holes))-1] == min(3*H, len(holes))
    if audit:
        # Even allowing an arbitrary compact residual schedule, test
        # each possible wait from zero and from any feasible previous day.
        calendar = [0] + holes
        for d in set(ds[:f]):
            e = shrink(d)
            for j in range(min(2*e, len(holes))+1):
                assert calendar[min(j+e, len(holes))] - calendar[j] <= d
    held = set(holes)
    singles = [t for t in range(1, length+1) if word[t] is None and t not in held]
    for j, t in enumerate(singles, 1):
        i = r+j-1
        assert t <= ds[i] and length+j - t <= ds[i]
        word[t] = i
    return small, word[1:] + list(range(r, n))*2, [t-1 for t in holes]


def check(ds, counts, audit=False):
    r = rank(ds)
    small, partial, holes = reduce_instance(ds, r, counts, audit)
    counts["tested"] += 1
    if small and min(small) < len(small):
        counts["noncyclic residual"] += 1
    # Only a test oracle for the smaller instance. The proof of existence
    # uses the 19/20 bound when there is at least one late date.
    for cut in range(len(small)+1):
        if not all(d >= max(len(small)-cut, j+3*cut) for j, d in enumerate(small[cut:], 1)):
            continue
        if not cut or small[0] >= cut:
            prefix = list(range(cut))*3
        elif all(d >= 3*i+1 for i, d in enumerate(small[:cut])):
            prefix = [i for i in range(cut) for _ in range(3)]
        else:
            continue
        short_word = prefix + list(range(cut, len(small)))*3
        break
    else:
        counts["lift only"] += 1
        return
    verify_schedule(3, small, short_word)
    for pos, i in zip(holes, short_word, strict=True):
        assert partial[pos] is None
        partial[pos] = i
    verify_schedule(3, ds, partial)
    counts["completed"] += 1


def boundary(limit, counts):
    for r in range(4, limit+1):
        n = 3*r + 4
        # All possible positive q at this n. Use equal slow deadlines
        # and up to two successive fast deadlines.
        for q in range(1, (r-2)//2+1):
            D = n + 2*r - q
            slow = [D]*(n-r)
            for first, last in combinations_with_replacement(range(1, (2*n+r-3)//2+1), 2):
                for cut in range(1, 2 if first == last else r):
                    if (cut*last + (r-cut)*first)*D > first*last*(3*r-q):
                        continue
                    check([first]*cut + [last]*(r-cut) + slow, counts, True)


def trials(number, counts):
    rng = Random(220327)
    for _ in range(number):
        r = rng.randint(4, 120)
        n = 3*r + rng.randint(4, r)
        q = rng.randint(1, 2*r - (n-1)//2)
        b = rng.randint(2*n-4*r+2*q-2, n)
        D = b + 2*r - q
        upper = (2*n+r-3)//2
        slow = []
        for j in range(r+1, n+1):
            low = max(n+(j-1)//2, j+2*r-q, slow[-1] if slow else 1)
            high = D if j <= b else 4*n
            slow.append(min(high, low+rng.choice((0, 0, 1, 2, r, n))))
        fast = [upper]*r
        # Lower a random number of prefixes while preserving the budget.
        budget = 1-density(slow)
        for _ in range(rng.randint(1, 7)):
            i = rng.randint(1, r)
            value = rng.choice((D//3, D//2, (n+2*r)//3, (n+2*r)//2, rng.randint(1, upper)))
            reduced = [min(value, d) for d in fast[:i]] + fast[i:]
            if density(reduced) <= budget:
                fast = reduced
        i = rng.randint(1, r)
        remaining = budget - density(fast[i:])
        d = (i*remaining.denominator + remaining.numerator - 1)//remaining.numerator
        if d <= fast[i-1]:
            fast[:i] = [d]*i
        check(fast+slow, counts, True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=6)
    parser.add_argument("--trials", type=int, default=1000)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    counts = Counter()
    check([15]*10, counts, True)
    check([5, 7] + [28]*16, counts, True)
    boundary(args.limit, counts)
    print("boundary and two smoke tests", dict(sorted(counts.items())))
    counts.clear()
    trials(args.trials, counts)
    print("trials", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
