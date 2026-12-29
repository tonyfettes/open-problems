#!/usr/bin/env python3
"""Check the unordered one-reservation criterion and two failed exchange rules."""
import argparse
from itertools import combinations_with_replacement, product

from check_last_visit_exchange import deadline
from check_second_visit_exchange import audit


def matching(ds, ms, final):
    # Earliest available date, processing intervals by increasing right endpoint.
    jobs = [(m, m, i) for i, m in enumerate(ms)]
    for i, (d, m) in enumerate(zip(ds, ms)):
        jobs.append((d, max(1, m-d), i))
        if final:
            jobs.append((m+d, 1, i))
    used, rows = set(), [[] for _ in ms]
    for hi, lo, i in sorted(jobs):
        t = lo
        while t in used:
            t += 1
        if t > hi:
            return False
        rows[i].append(t)
        used.add(t)
    assert all(deadline(tuple(sorted(row))) <= d for d, row in zip(ds, rows))
    return True


def count_test(ds, ms):
    if len(set(ms)) != len(ms):
        return False
    marks = list(zip(ds, ms))
    if any(i > t for i, t in enumerate(sorted([*ds, *ms, *(d+m for d, m in marks)]), 1)):
        return False
    for t in set(ds):
        for s in {a for d, m in marks for a in (m-d-1, m-1) if 1 <= a < t}:
            if sum((s < m <= t) + (d <= t and m-d > s) for d, m in marks) > t-s:
                return False
    return True


def brute():
    cases = 0
    for n in range(1, 5):
        for ds in combinations_with_replacement(range(1, 6), n):
            for ms in product(*(range(1, 2*d+1) for d in ds)):
                assert matching(ds, ms, True) == count_test(ds, ms)
                cases += 1
    return cases


def optimum(ds):
    """Exhaustive comparison for the smallest lexicographic example."""
    best, witness = (), ()
    initial = [2*d for d in ds]

    def signature(ms):
        return tuple(sorted(t for d, m in zip(ds, ms) for t in (m, m+d)))

    def search(ms):
        nonlocal best, witness
        k = len(ms)
        if k == len(ds):
            best, witness = signature(ms), ms
            return
        hi = ms[-1]-1 if k and ds[k] == ds[k-1] else 2*ds[k]
        for m in range(hi, 0, -1):
            if m in ms:
                continue
            probe = ms+(m,)
            if signature(probe+tuple(initial[k+1:])) <= best:
                break
            if matching(ds[:k+1], probe, False):
                search(probe)
    search(())
    return witness


def scaled(rows, k):
    return [tuple((t-1)*k+j for t in row) for row in rows for j in range(1, k+1)]


def families(k):
    ds = [6*k]*(3*k)+[9*k]*(3*k)+[12*k]*(2*k)
    marks = [*range(9*k+1, 12*k+1), *range(15*k+1, 18*k+1), *range(13*k+1, 15*k+1)]
    assert len(set(marks+[m-d for d, m in zip(ds, marks)])) == 16*k
    assert all(d < m <= 2*d for d, m in zip(ds, marks))
    assert sum((m <= 18*k)+(m+d <= 18*k)+(d <= 18*k) for d, m in zip(ds, marks)) == 19*k
    rows = [(6, 12, 18), (5, 11, 15), (1, 3, 9), (8, 17, 21),
            (7, 16, 20), (4, 13, 19), (10, 22, 24), (2, 14, 23)]
    audit(scaled(rows, k), ds, [3]*len(ds))

    ds = [4*k]*(2*k)+[5*k]*(2*k)+[10*k]*k
    partial = [(3, 11), (1, 5, 8), (2, 7, 12), (4, 9, 13), (6, 10, 14)]
    full = [(4, 8, 12), (2, 3, 7), (5, 10, 13), (1, 6, 11), (9, 14, 15)]
    dates = scaled(full, k)
    audit(dates, ds, [3]*len(ds))
    dates[k-1::k] = [tuple(t*k for t in row) for row in partial]
    for i, j in ((k-1, 3*k-1), (3*k-1, k-1)):
        assert sorted(t for row in dates for t in row) == list(range(1, 15*k))
        assert all(len(row) == 3 and deadline(row) <= d
                   for s, (row, d) in enumerate(zip(dates, ds)) if s != i)
        opts = [t for t in range(1, 3*ds[i]+1) if t not in dates[i]
                and deadline(tuple(sorted((*dates[i], t)))) <= ds[i]]
        assert opts == [7*k] and 7*k in dates[j]
        dates[i] = tuple(sorted((*dates[i], 7*k)))
        dates[j] = tuple(t for t in dates[j] if t != 7*k)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10)
    args = parser.parse_args()
    assert __debug__ and args.limit >= 1
    print("reservation vectors", brute())
    witness = optimum((6, 6, 6, 9, 9, 9, 12, 12))
    assert witness == (12, 11, 10, 18, 17, 16, 15, 14)
    print("lexicographic optimum", witness)
    for k in range(1, args.limit+1):
        families(k)
    print("both examples through dilation", args.limit)


if __name__ == "__main__":
    main()
