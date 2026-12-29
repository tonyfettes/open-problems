#!/usr/bin/env python3
"""Construct late_slots.md and spread_late_slots.md calendars and audit lifts."""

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


def extended_dates(ds, r, early, word, D, W, q):
    """Use the last late date and send middle visits as far right as possible."""
    m = sum(map(len, early.values()))
    B, P = 3*r-q, W-q
    V = P-6
    assert P >= D >= 6*q+11 and P*density(ds[:r]) <= B
    assert P < 3*B and P*(3*r+q) >= 9*q*B
    for k, group in early.items():
        s = len(group)
        if k == 2:
            p = P//2-s
        else:
            p = (P*(B+s) + 3*B-1)//(3*B) - s
        for j, (t, i) in enumerate(group, 1):
            p = max(p+1, t-(k-1)*ds[i])
            assert p <= ds[i] and word[p] is None
            word[p] = i
            if k == 3:
                assert 3*p <= W-s+3*j+2
                mid = min(p+ds[i], D-s+j)
                assert mid > p and mid+ds[i] >= t and word[mid] is None
                assert mid > B or mid-p == ds[i]
                word[mid] = i
    H = (P-2*m+2)//9
    assert 9*H >= V-2*m
    small = [max(min(d, H), d-m) for d in ds[:r-m]]

    # Check the secant bound for every actual deadline.
    small_group = len(early[3]) <= 1
    A = Fraction(P) if small_group else Fraction(W, 2)
    h = Fraction(V-2*m, 9)
    assert A >= ds[r-m-1] and A > h+m
    alpha = (1+m/h)*A/(A-m)
    beta = m/(h*(A-m))
    assert all(1 <= e*(alpha/d-beta) for d, e in zip(ds[:r-m], small, strict=True))
    if small_group:
        R = Fraction(3*r-3*m+1, P)
    else:
        R = Fraction(B - len(early[2]), P)-len(early[3])/A
    assert density(ds[:r-m]) <= R
    assert R*alpha-(r-m)*beta < Fraction(19, 20)
    return H, small


def place_slow(ds, r, word, singles, length, counts, audit):
    needs = [max(t, length+j-t) for j, t in enumerate(singles, 1)]
    counts["increasing order fails"] += any(c > d for c, d in zip(needs, ds[r:], strict=True))
    if audit:
        for d in set(ds[r:]):
            assert sum(c <= d for c in needs) >= bisect_right(ds, d)-r
    repeat = [None]*len(singles)
    for i, j in enumerate(sorted(range(len(singles)), key=needs.__getitem__), r):
        assert needs[j] <= ds[i]
        word[singles[j]] = repeat[j] = i
    return word[1:] + repeat*2


def reduce_instance(ds, r, counts, audit=False, extended=False):
    """Return tightened deadlines, a partial word and the empty positions."""
    n = len(ds)
    length = n + 2*r
    assert ds == sorted(ds) and density(ds) <= 1 and r == rank(ds)
    assert (8*r+12 <= 3*n if extended else 3*r+4 <= n)
    late = late_dates(ds, r, length)
    q = len(late)
    assert q == max(0, max(i + 2*r - ds[i-1] for i in range(r+1, n+1)))
    if not q:
        counts["prefix"] += 1
        return ds[:r], [None]*(3*r) + list(range(r, n))*3, list(range(3*r))
    D = late[0] - 1
    B = 3*r - q
    assert D >= 2*n - 2*r + q - 2
    if not extended:
        assert 2*q <= r-2 and D >= 9*q and 3*D - 2*length > 6*q and 4*D - 3*length > 6*q
    assert D > ds[r-1] and D * density(ds[:r]) <= B
    counts["holes in late dates"] += late[-1] - late[0] + 1 > q

    W = late[-1] if extended else length
    jobs = sorted((min(k*d, W), d, i, k) for i, d in enumerate(ds[:r]) for k in (1, 2, 3))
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
    assert len(early[3]) <= 1 or 2*ds[early[3][-1][1]] < W
    counts["two late visits"] += bool(early[2])
    counts["one late visit"] += bool(early[3])
    counts["both groups"] += bool(early[2] and early[3])
    counts["tied fast deadline"] += len(set(ds[:r])) < r

    if audit:
        for k, group in early.items():
            for j, (_, i) in enumerate(group):
                for u, (other, h) in enumerate(group[:j+1]):
                    assert other + j-u <= (k-1)*ds[h] + ds[i]

    if extended:
        H, small = extended_dates(ds, r, early, word, D, W, q)
    else:
        for k, group in early.items():
            s = len(group)
            p = D//k + 1 - s
            for j, (t, i) in enumerate(group):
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
        for d, e in set(zip(ds[:f], small, strict=True)):
            for j in range(min(2*e, len(holes))+1):
                assert calendar[min(j+e, len(holes))] - calendar[j] <= d
    held = set(holes)
    singles = [t for t in range(1, length+1) if word[t] is None and t not in held]
    if extended:
        result = place_slow(ds, r, word, singles, length, counts, audit)
        return small, result, [t-1 for t in holes]
    for j, t in enumerate(singles, 1):
        i = r+j-1
        assert t <= ds[i] and length+j - t <= ds[i]
        word[t] = i
    return small, word[1:] + list(range(r, n))*2, [t-1 for t in holes]


def check(ds, counts, audit=False, extended=False):
    r = rank(ds)
    small, partial, holes = reduce_instance(ds, r, counts, audit, extended)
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


def boundary(limit, counts, extended):
    for r in range(3 if extended else 4, limit+1):
        n = (8*r+2)//3+4 if extended else 3*r + 4
        # All possible positive q at this n. Use equal slow deadlines
        # and up to two distinct fast deadlines.
        for q in range(1, 2*r - (n-1)//2+1):
            D = n + 2*r - q
            slow = [D]*(n-r)
            for first, last in combinations_with_replacement(range(1, (2*n+r-3)//2+1), 2):
                for cut in range(1, 2 if first == last else r):
                    if (cut*last + (r-cut)*first)*D > first*last*(3*r-q):
                        continue
                    check([first]*cut + [last]*(r-cut) + slow, counts, True, extended)


def trials(number, counts, extended):
    rng = Random(220327)
    for _ in range(number):
        if extended:
            r = rng.randint(3, 160)
            n = (8*r+2)//3 + 4
            if rng.randrange(2):
                n = rng.randint(n, 4*r)
        else:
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
        check(fast+slow, counts, True, extended)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=6)
    parser.add_argument("--trials", type=int, default=1000)
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    extended = args.extended
    if not __debug__:
        parser.error("assertions must be enabled")
    counts = Counter()
    check([15]*10, counts, True, extended)
    check([5, 7] + [28]*16, counts, True, extended)
    boundary(args.limit, counts, extended)
    print("boundary and two smoke tests", dict(sorted(counts.items())))
    if extended:
        example = Counter()
        check([28]*15 + [51] + [65]*28, example, True, True)
        assert example["increasing order fails"] == example["completed"] == 1
        print("replayed the 44-task reassignment")
    counts.clear()
    trials(args.trials, counts, extended)
    print("trials", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
