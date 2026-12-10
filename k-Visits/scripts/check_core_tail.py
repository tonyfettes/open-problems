#!/usr/bin/env python3
"""Exhaustive compact k-Visits decision for small core-plus-tail instances."""
from functools import cache
from fractions import Fraction


def feasible(deadlines, k):
    # (deadline, visits remaining, latest next visit relative to current day)
    # Initially current day is zero. Each recursive edge advances one day.
    @cache
    def dfs(state):
        if not state:
            return True
        if any(slack <= 0 for _, _, slack in state):
            return False
        for t in sorted({s for d, c, s in state}):
            if sum(min(c, 1+(t-s)//d) for d,c,s in state if s<=t)>t:
                return False
        # Equal states are interchangeable, even if their labels differ.
        for i, (d,c,s) in enumerate(state):
            if i and state[i]==state[i-1]:
                continue
            nxt=[(D,C,S-1) for j,(D,C,S) in enumerate(state) if i!=j]
            if c>1:
                nxt.append((d,c-1,d))
            if dfs(tuple(sorted(nxt))):
                return True
        return False
    return dfs(tuple(sorted((d,k,d) for d in deadlines)))


def main():
    for k,d in [(4,(4,5,5,5,10)),(4,(5,6,6,6,6,12)),(5,(4,5,5,5,11)),(6,(4,5,5,5,15))]:
        assert not feasible(d,k), (k,d)
        assert feasible(d[:-1]+(d[-1]+1,),k), (k,d)
        print(k,d,sum(Fraction(1,x) for x in d),'infeasible; next tail feasible',flush=True)


if __name__=='__main__':
    main()
