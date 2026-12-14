#!/usr/bin/env python3
"""Check the fractional calendars and D=1 path of fractional_pair_obstruction.md."""

import argparse
from collections import Counter
from fractions import Fraction

# X, U, V, W, Y, Z, D. A date appears twice and a different date is free.
BASE = (
    ((1, 2, 3), (3, 10, 15), (4, 11, 16), (5, 12, 18), (6, 13, 19), (7, 14, 20), (9, 17, 21)),
    ((1, 5, 9), (3, 10, 15), (4, 11, 16), (5, 12, 18), (6, 13, 19), (7, 14, 21), (8, 17, 20)),
    ((1, 5, 10), (2, 8, 15), (4, 11, 16), (5, 12, 18), (6, 13, 19), (7, 14, 21), (9, 17, 20)),
    ((1, 5, 10), (3, 8, 14), (4, 11, 16), (7, 12, 18), (6, 13, 19), (2, 9, 15), (8, 17, 20)),
    ((5, 10, 14), (1, 8, 15), (4, 11, 18), (6, 12, 19), (7, 13, 20), (2, 9, 16), (8, 17, 21)),
)


def lift(n, row):
    def extend(t):
        r, c = divmod(t-1, 7)
        return r*n + c+1 + (n-7 if c >= 5 else 0)
    return [tuple(map(extend, a)) for a in row]+[(i, n+i, 2*n+i) for i in range(6, n-1)]


def valid(d, triple):
    a, b, c = triple
    assert 1 <= a < b < c and max(a, b-a, c-b) <= d


def packed(n, triples):
    count = Counter(day for triple in triples for day in triple)
    assert len(count) == 3*n-1 and sum(count.values()) == 3*n
    double, = [day for day in count if count[day] == 2]
    hole, = set(range(1, 3*n+1))-count.keys()
    return double, hole


def intervals(n, ds, ms):
    assert len(ms) == len(set(ms)) == n
    return [((max(1,m-d),min(d,m-1)), (m,m), (m+1,min(3*n,m+d)))
            for d,m in zip(ds,ms,strict=True)]


def overload(windows, left, right):
    return sum(left <= a and b <= right for row in windows for a,b in row)-(right-left+1)


def check_path(n, *, all_intervals):
    ds = [n-2]+[n]*5+[n+2]+[n]*(n-7)
    states = [lift(n, a) for a in BASE]
    first = states[0].copy()
    first[0] = (1,2,n+1)
    for d, visits in zip([n-1]+ds[1:],first,strict=True):
        valid(d, visits)
    assert sorted(t for a in first for t in a) == list(range(1,3*n+1))
    witness = [(1,n), (3,3*n), (4,3*n), (1,2*n-1), (4,3*n)]
    loads = [(3,n+1), (5,2), (5,3), (n+1,3*n), (n+1,3)]
    mats = []
    for s, triples in enumerate(states):
        assert packed(n, triples) == loads[s]
        for d, visits in zip(ds, triples, strict=True):
            valid(d, visits)
        jobs = intervals(n,ds,[v[1] for v in triples])
        assert overload(jobs, *witness[s]) == 1
        mats.append(jobs)
    for s in range(4):
        j, = [i for i in range(n) if states[s][i][1] != states[s+1][i][1]]
        assert j == (0,1,5,0)[s]
        for k in (s,s+1):
            l,r = witness[k]
            assert any(l <= a and b <= r for a,b in mats[k][j])
    if all_intervals:
        for l in range(1,3*n+1):
            for r in range(l,3*n+1):
                assert overload(mats[0],l,r)+overload(mats[-1],l,r) <= 0
    # A three-move path must place at least one neutral before X.
    basic = [n-2]+[n]*(n-2)+[n+2]
    for early in (1, 2):
        ms = [n+3, n+early]+list(range(n+4,2*n+1))+[2*n+3]
        jobs = intervals(n,basic,ms)
        assert overload(jobs,4,3*n) == 2
    ms = [2,n+1,n+2]+list(range(n+4,2*n))+[2*n+3]
    jobs = intervals(n,basic,ms)
    assert overload(jobs,1,n) == overload(jobs,n+1,n+2) == 1


def check_endpoint(n):
    short = [(1,2,3), (n-2,n+3,2*n+1), (n-1,2*n-2,2*n+3)]
    long = [(1,n+2,2*n+1), (n+1,2*n-1,3*n-2), (n+1,2*n+2,3*n-1)]
    columns = []
    for p in range(1,n+1):
        mult = 1 if p == 1 else 2 if p in {2,3,n-2,n-1} else 3
        columns.extend([(p,p+n,p+2*n)]*mult)
    assert len(columns) == 3*(n-2)
    used = Counter()
    for d, rows in [(n-1,short),(n+1,long),(n,columns)]:
        for t in rows:
            valid(d,t)
            used.update(t)
    assert used == Counter({i:3 for i in range(1,3*n+1)})
    assert Fraction(1,n-1)+Fraction(n-2,n)+Fraction(1,n+1) == 1+Fraction(2,n**3-n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=100)
    parser.add_argument("--intervals", type=int, default=20)
    args = parser.parse_args()
    assert __debug__ and args.max_n >= 7
    for n in range(6, args.max_n+1):
        check_endpoint(n)
        if n >= 7:
            check_path(n, all_intervals=n <= args.intervals)
    print("endpoint 6..%d, path 7..%d, interval pairs 7..%d" %
          (args.max_n,args.max_n,min(args.intervals,args.max_n)))


if __name__ == "__main__":
    main()
