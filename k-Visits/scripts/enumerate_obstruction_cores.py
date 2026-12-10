#!/usr/bin/env python3
"""Enumerate irreducible local insertion obstructions by sorted deadline order."""
from functools import cache
from itertools import combinations_with_replacement, permutations
from math import lcm
from fractions import Fraction
import argparse


@cache
def profiles(m):
    return tuple(sorted({tuple(sorted(i+j for i,j in enumerate(p,1)))
                         for p in permutations(range(1,m+1))}))


@cache
def insertable(d):
    m=len(d)
    if sum(d)<m*(m+1):
        return False
    if all(x>=m+1 for x in d):
        return True
    return any(all(a<=b for a,b in zip(r,d)) for r in profiles(m))


def enumerate_cores(m):
    scale=lcm(*range(1,2*m))
    weights={i:scale//i for i in range(2,2*m)}
    for d in combinations_with_replacement(range(2,2*m),m):
        density=sum(weights[x] for x in d)
        if density>scale or not insertable(d[:-1]) or insertable(d):
            continue
        yield d,Fraction(density,scale)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--max-size',type=int,default=7)
    args=p.parse_args()
    for m in range(2,args.max_size+1):
        cores=list(enumerate_cores(m))
        best=min(r for _,r in cores)
        minimizers=[d for d,r in cores if r==best]
        print(m,len(cores),best,minimizers,flush=True)
        assert best==Fraction(1,m)+Fraction(m-1,m+1)
        assert minimizers==[(m,)+(m+1,)*(m-1)]


if __name__=='__main__':
    main()
