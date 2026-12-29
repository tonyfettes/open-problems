#!/usr/bin/env python3
"""Exact compact-phase fractions and supported-anchor deficiency diagnostics.

Run from the repo root:
  python3 -B 3-Visits/scripts/anchors/check_hall_compressed_phases.py
  python3 -B 3-Visits/scripts/anchors/check_hall_compressed_phases.py --min-n 6 --max-n 7 --minimal
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from functools import lru_cache
from bisect import bisect_left
from collections import Counter
from math import lcm
import argparse
from hall_exchange_check import deficiency


def inverse_grid(ds,k):
    T=k*len(ds); grid=[Q(0)]
    t=0; mass=Q(0); rate=sum(Q(1,d) for d in ds)
    for u in sorted(set(k*d for d in ds)):
        end=mass+(u-t)*rate
        while len(grid)<=T and len(grid)<=end:
            grid.append(t+(len(grid)-mass)/rate)
        mass=end; t=u
        rate-=sum(Q(1,d) for d in ds if k*d==u)
    assert len(grid)==T+1 and mass==T
    return grid


def phase_support(ds,k=3):
    assert sum(Q(1,d) for d in ds)<=1
    grid=inverse_grid(ds,k); T=k*len(ds); out=[]
    for d in ds:
        cuts=sorted({Q(0),Q(d)}|{t%d for t in grid if 0<t<k*d})
        p={}
        for a,b in zip(cuts,cuts[1:]):
            x=(a+b)/2
            dates=tuple(bisect_left(grid,x+j*d) for j in range(k))
            assert 1<=dates[0]<=d and all(1<=v-u<=d for u,v in zip(dates,dates[1:]))
            p[dates]=p.get(dates,Q(0))+(b-a)/d
        assert sum(p.values())==1 and len(p)<=T
        if k==3:
            from math import floor,ceil
            F=lambda t:sum(min(Q(k),Q(t,e)) for e in ds)
            assert {v[1] for v in p}==set(range(floor(F(d))+1,ceil(F(2*d))+1))
        out.append(p)
    mass=[Q(0)]*(T+1)
    for p in out:
        for dates,w in p.items():
            for t in dates:mass[t]+=w
    assert mass==[Q(0)]+[Q(1)]*T
    return out


def exact_cover(support):
    choices=[tuple(sum(1<<(t-1) for t in dates) for dates in p) for p in support]
    choices.sort(key=len)
    @lru_cache(None)
    def go(i,used):
        if i==len(choices):return True
        return any(not(m&used) and go(i+1,used|m) for m in choices[i])
    return go(0,0)


def best_anchor(ds,support,ordered=False):
    domains=[sorted({v[1] for v in p}) for p in support]
    n=len(ds); best=3*n; witness=None
    def go(ms):
        nonlocal best,witness
        if best==0:return
        i=len(ms)
        if i==n:
            z=deficiency(ds,ms)
            if z<best:best,witness=z,ms
            return
        for m in domains[i]:
            if m in ms:continue
            if i and (ordered or ds[i]==ds[i-1]) and m<=ms[-1]:continue
            go(ms+(m,))
    go(())
    assert witness is not None
    return best,witness


def profiles(n,cap,minimal):
    den=lcm(*range(1,cap+1)); w=[0]+[den//d for d in range(1,cap+1)]
    if not minimal:
        for ds in combinations_with_replacement(range(1,cap+1),n):
            if sum(w[d] for d in ds)<=den:yield ds
        return
    for pref in combinations_with_replacement(range(1,cap+1),n-1):
        left=den-sum(w[d] for d in pref)
        if left<w[cap]:continue
        d=max(pref[-1],(den+left-1)//left)
        if d>cap:continue
        ds=pref+(d,); s=den-left+w[d]
        if any(x>1 and s-w[x]+w[x-1]<=den for x in set(ds)):continue
        yield ds


def run(n,minimal):
    count=miss=0; hist=Counter(); ordered=Counter()
    for ds in profiles(n,3*n-2,minimal):
        count+=1; p=phase_support(ds); cover=exact_cover(p); miss+=not cover
        z,_=best_anchor(ds,p,ordered=True); ordered[z]+=1
        if cover or z==0:best=0
        else:best,_=best_anchor(ds,p)
        hist[best]+=1
        if best>1 or z>1:print('larger deficiency',ds,best,z,flush=True)
    print(n,'minimal' if minimal else 'all','profiles',count,'phase failures',miss,
          'best',dict(sorted(hist.items())),'ordered',dict(sorted(ordered.items())),flush=True)


if __name__=='__main__':
    p=phase_support((2,3,6)); assert not exact_cover(p) and best_anchor((2,3,6),p)[0]==0
    p=phase_support((3,4,4,6)); assert not exact_cover(p) and best_anchor((3,4,4,6),p)[0]==1
    a=argparse.ArgumentParser(); a.add_argument('--min-n',type=int,default=2); a.add_argument('--max-n',type=int,default=5); a.add_argument('--minimal',action='store_true'); args=a.parse_args()
    for n in range(args.min_n,args.max_n+1):run(n,args.minimal)
