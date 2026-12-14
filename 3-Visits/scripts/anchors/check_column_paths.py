#!/usr/bin/env python3
"""Check the spacing witnesses and the collision-free column recurrence."""

import argparse
from fractions import Fraction
from itertools import combinations_with_replacement
from math import ceil, lcm


def replay(D, r, jobs):
    cols = set()
    used = set()
    for d, dates in jobs:
        assert len(dates) == 3
        prev = 0
        for t in sorted(dates):
            assert t not in used and 0 < t-prev <= d
            cols.add(1+(t-1)%D)
            used.add(t)
            prev = t
    assert len(cols) <= r


def spacing(k, w):
    A = (2*k-3)*w
    G = 2*A
    D = (k+1)*G
    B = G-2*w
    a, b = k*G-A, k*G+2*w
    assert Fraction(1,a)+Fraction(k-1,b) == Fraction(1,G)
    gaps = [G+A,G]+[B]*(k-2)+[B+w]
    P = [0,1]
    for dx in gaps[:-1]:
        P.append(P[-1]+dx)
    assert P[-1]+gaps[-1] == P[1]+D
    assert len(set(t%G for t in P[1:])) == k
    for _ in range(2):
        P.extend([D+t for t in P[-(k+1):]])
    jobs = [(a, (P[1], P[2], P[2+k]))]
    jobs += [(b, (P[j], P[j+k], P[j+2*k])) for j in range(3,k+2)]
    replay(D, k+1, jobs)


def chain(D, r, ds, initial=1):
    p = [initial]
    b = [0]
    used = {initial}
    rows = []
    for d in ds:
        q, rem = divmod(p[-1]+D-1,d)
        p.append(rem+1)
        b.append(q-1)
        first = [p[-1]+j*d for j in range(min(2,q-1)+1)]
        if used.intersection(first):
            return False
        used.update(first)
        rows.append(first)
    assert len(used) <= r
    jobs = []
    for i, d in enumerate(ds,1):
        visits = rows[i-1]
        if b[i] <= 1:
            visits.append(D+p[i-1])
        if not b[i]:
            if i == 1:
                visits.append(initial)
            elif not b[i-1]:
                visits.append(2*D+p[i-2])
            else:
                visits.append(D+p[i-1]+ds[i-2])
        jobs.append((d, visits))
    replay(D, r, jobs)
    return True


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=13)
    parser.add_argument("--size", type=int, default=100)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("run without -O")
    for k in range(4,args.size+1):
        for w in (1, 2, 10, 1000*k, 10**50):
            spacing(k, w)
    for p in range(1,5):
        assert not chain(7, 6, (4,5,5,5), p)
    replay(7, 6, [(4,(1,2,6)), (5,(3,8,11)), (5,(4,9,12)), (5,(5,10,13))])
    count = success = 0
    for D in range(3,args.limit+1):
        unit = lcm(*range(1,D+1))
        for n in range(1,D-1):
            for ds in combinations_with_replacement(range(2,D),n):
                total = sum(unit*D//d for d in ds)
                if total > unit*(D-1):
                    continue
                count += 1
                success += chain(D, ceil(Fraction(total,unit)), ds)
    print("spacing witnesses", 5*max(0,args.size-3))
    print("profiles", count, "collision-free", success, "collisions", count-success)


if __name__ == "__main__":
    main()
