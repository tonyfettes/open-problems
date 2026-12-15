#!/usr/bin/env python3
"""Tail suffix reduction and exact local six-date exchanges for mixed 3-Visits."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from time import monotonic

from check_mixed_middle_row import (base, boundaries, common_intervals, core,
    exhaustive, interval_match, lift_large, lift_small, middle_intervals,
    random_profiles, replay, tight_profiles)

PARTITIONS = tuple((a,tuple(i for i in range(6) if i not in a))
                   for a in combinations(range(6),3))


def round_core(D,r,ds):
    """Return shortest prefix admitting direct restoration of the entire suffix."""
    c=D-r
    # First visit of suffix index i (zero based) is 3*c+2*t+i+1.
    # For each t check a suffix minimum of e_i-i-1.
    bound=float('inf')
    best=len(ds)
    for t in range(len(ds)-1,-1,-1):
        bound=min(bound,ds[t]-t-1)
        if 3*c+2*t <= bound and ds[t]>=len(ds)-t:
            best=t
    return ds[:best]


def peel(D,r,ds):
    """Repeat round-suffix peeling; return core and restoration word."""
    c=D-r
    blocks=[]
    while True:
        new=round_core(D,r,ds)
        if len(new)==len(ds):
            break
        blocks.append(list(range(c+len(new),c+len(ds)))*3)
        ds=new
    return ds,[j for b in reversed(blocks) for j in b]


def two_columns(D,r,ds):
    """Disjoint two-column blocks with three or four labels each."""
    k=len(ds); c=D-r; t=k-r
    if not 1<=t<=r: return None
    for h in range(max(0,t-r//2),t//2+1):
        g=t-2*h; a=g+h
        # First g blocks get one outer, last h get two.
        outer_cols=[2*j-1 for j in range(1,g+1)] + list(range(2*g+1,2*a+1))
        if any(ds[r+i-1]<2*D+p for i,p in enumerate(outer_cols,1)):
            continue
        if any(ds[r-a+j-1] < (D+2*j if j<=g else max(D+2*j,2*D-j))
               for j in range(1,a+1)):
            continue
        word=[None]*(3*D+3*t)
        def put(label,dates):
            for day in dates:
                assert word[day-1] is None
                word[day-1]=label
        for j in range(1,a+1):
            x,y=2*j-1,2*j
            put(c+j-1,(x,y,D+x))
            middle=c+r-a+j-1
            if j<=g:
                put(middle,(D+y,2*D+y,3*D+j))
            else:
                put(middle,(D+y,3*D+j,3*D+a+t+j-g))
        for i,p in enumerate(outer_cols,1):
            put(c+r+i-1,(2*D+p,3*D+a+i,3*D+a+t+h+i))
        for x,j in enumerate(range(c+a,c+r-a),2*a+1):
            put(j,(x,D+x,2*D+x))
        for x,j in enumerate(range(c),r+1):
            put(j,(x,D+x,2*D+x))
        replay(D,r,ds,word)
        return word
    return None


def legal_interval(dates,d,D):
    """All dates are (constant, coefficient of x), in increasing time order."""
    lo,hi=1,D
    prev=(0,0)
    for a,b in dates:
        u,v=a-prev[0],b-prev[1]
        if v==0:
            if not 1<=u<=d:
                return None
        elif v==1:
            lo=max(lo,1-u); hi=min(hi,d-u)
        else:
            assert v==-1
            lo=max(lo,u-d); hi=min(hi,u-1)
        prev=(a,b)
    return (lo,hi) if lo<=hi else None


def exchange_options(D,r,ds,data,cut):
    """Options are (lo, hi, donor index or -1, partition, affine dates)."""
    k=len(ds); c=D-r; large=data is not None
    H=3*D+max(0,2*(k-2*r))
    outer=list(range(r,k))
    if large:
        w=data[0]
        where={i:[] for i in outer}
        for t,j in enumerate(w,1):
            if j>=D:
                where[j-c].append((t+(D if t>cut else 0),0))
    options=[]
    for j in range(r):
        e=ds[j]; E=H+j+1; G=H+k+j+1
        choices=[]
        if large:
            z=legal_interval(((cut,1),(E,0),(G,0)),e,D)
            if z: choices.append((*z,-1,(),()))
        else:
            choices.append((1,D,-1,(),()))
        for o in outer:
            F=H+o+1
            if large:
                a,b=where[o]
                ds6=tuple([p for p in (a,b) if p[0]<=cut]+[(cut,1)]+[p for p in (a,b) if p[0]>cut]+[(E,0),(F,0),(G,0)])
            else:
                ds6=((0,1),(D,1),(2*D,1),(E,0),(F,0),(G,0))
            assert len(ds6)==6
            cand=[]
            for short,long in PARTITIONS:
                z1=legal_interval(tuple(ds6[i] for i in short),e,D)
                if z1 is None: continue
                z2=legal_interval(tuple(ds6[i] for i in long),ds[o],D)
                if z2 is None: continue
                lo=max(z1[0],z2[0]); hi=min(z1[1],z2[1])
                if lo<=hi: cand.append((lo,hi,o,short,ds6))
            # Intervals with the same donor and a containing interval are redundant.
            for opt in sorted(cand,key=lambda p:(p[0],-p[1])):
                if not any(q[2]==o and q[0]<=opt[0] and q[1]>=opt[1] for q in choices):
                    choices.append(opt)
        # Prefer the unchanged template, then wide intervals.
        choices.sort(key=lambda p:(p[2]!=-1,-(p[1]-p[0]),p[2],p[0]))
        options.append(choices)
    return options


def match_exchanges(D,r,ds,data,cut,budget):
    """Exact if exhausted; 'limit' is distinct from a negative result."""
    c=D-r; k=len(ds); large=data is not None
    common=common_intervals(D,*data[1:],cut) if large else []
    opts=exchange_options(D,r,ds,data,cut)
    nodes=0; selected={}; intervals=[]; used=set()
    def rec(left):
        nonlocal nodes
        if nodes>=budget: return 'limit'
        nodes+=1
        if not left:
            if not large and len(used)!=k-r: return None
            match=interval_match(common+intervals,D)
            return (dict(selected),match) if match is not None else None
        if not large and k-r-len(used)>len(left): return None
        pools=[([p for p in opts[j] if p[2] not in used
                   and (large or p[2]!=-1 or k-r-len(used)<len(left))],j) for j in left]
        choices,j=min(pools,key=lambda p:(len(p[0]),ds[p[1]],p[1]))
        rest=tuple(i for i in left if i!=j)
        for p in choices:
            lo,hi,o,*_=p
            intervals.append((lo,hi,c+j)); selected[j]=p
            if o>=0: used.add(o)
            if interval_match(common+intervals,D) is not None:
                ans=rec(rest)
                if ans is not None: return ans
            if o>=0: used.remove(o)
            intervals.pop(); del selected[j]
        return None
    ans=rec(tuple(range(r)))
    return ans,nodes


def assemble(D,r,ds,data,cut,answer):
    selected,cols=answer
    c=D-r; k=len(ds); large=data is not None
    H=3*D+max(0,2*(k-2*r))
    if large:
        old=lift_large(D,r,ds,data,cols,tuple(range(r)),cut)
        out=list(old)
    else:
        out=[None]*(H+k+r)
        for j,x in zip(range(c),sorted(set(range(1,D+1))-set(cols.values()))):
            for t in (x,D+x,2*D+x): out[t-1]=j
    for j,opt in selected.items():
        _,_,o,short,dates=opt
        x=cols[c+j]
        if o==-1:
            if not large:
                for t in (x,D+x,2*D+x): out[t-1]=c+j
            continue
        for i,(a,b) in enumerate(dates):
            out[a+b*x-1]=c+(j if i in short else o)
    word=[j for j in out if j is not None]
    replay(D,r,ds,word)
    return word


def old_lift(D,r,ds,data,all_cuts=True):
    k=len(ds); W=max(0,2*(k-2*r)); order=tuple(range(r))
    if k<=r: return list(range(D-r+k))*3
    cuts=range(D,-1,-1) if data is not None and all_cuts else (D,)
    # Empty middle intervals are independent of cut.
    if any(2*d<3*D+W+j for j,d in enumerate(ds[:r],1)): return None
    for cut in cuts:
        intervals=(common_intervals(D,*data[1:],cut) if data else [])+middle_intervals(D,r,ds,W,order,cut)
        cols=interval_match(intervals,D)
        if cols is not None:
            return lift_large(D,r,ds,data,cols,order,cut) if data else lift_small(D,r,ds,cols,order)
    return None


def attempt(D,r,ds,stats,examples,budget,all_cuts):
    assert 0<r and D>=7*r and tuple(sorted(ds))==ds
    assert all(d>D for d in ds) and sum(Q(D,d) for d in ds)<=r
    assert sum(d<2*D for d in ds)<=r
    stats['profiles']+=1
    reduced=core(D,r,ds)
    data=base(D,r,reduced) if len(reduced)>2*r else None
    word=old_lift(D,r,reduced,data)
    if word is not None:
        replay(D,r,ds,word+[i for i in range(D-r+len(reduced),D-r+len(ds)) for _ in range(3)])
        stats['old']+=1
        return
    ds2,restore=peel(D,r,ds)
    if len(ds2)<len(reduced): stats['stronger reduction']+=1
    data2=base(D,r,ds2) if len(ds2)>2*r else None
    word=old_lift(D,r,ds2,data2)
    if word is not None:
        replay(D,r,ds,word+restore)
        stats['peeled']+=1
        return
    k=len(ds2); assert k>r
    stats['exchange attempts']+=1
    cuts=(range(D,-1,-1) if all_cuts else (D,)) if data2 else (D,)
    limited=False
    for cut in cuts:
        ans,nodes=match_exchanges(D,r,ds2,data2,cut,budget)
        stats['nodes']+=nodes
        if ans=='limit': limited=True; continue
        if ans is None: continue
        word=assemble(D,r,ds2,data2,cut,ans)
        replay(D,r,ds,word+restore)
        stats['exchanged']+=1
        stats['large exchange' if data2 else 'small exchange']+=1
        stats['shifted exchange']+=cut!=D
        stats['donors']+=sum(p[2]>=0 for p in ans[0].values())
        tag='large success' if data2 else 'small success'
        if tag not in examples: examples[tag]=(D,r,ds,ds2,cut,word+restore)
        return
    block=two_columns(D,r,ds2)
    if block is not None:
        replay(D,r,ds,block+restore)
        stats['two-column']+=1
        if 'two-column success' not in examples:
            examples['two-column success']=(D,r,ds,ds2,D,block+restore)
        return
    tag='limited' if limited else 'exhausted'
    stats[tag]+=1
    tag=('large ' if data2 else 'small ')+tag
    stats[tag]+=1
    key=(D,r,ds,ds2)
    if tag not in examples or key<examples[tag]: examples[tag]=key


def exhaustive_profiles(D,r):
    for ds in exhaustive(D,r):
        yield D,r,ds


def regressions():
    # Density-one scale family, beyond the one-column template.
    for u in range(1,101):
        D,r=14*u,2*u
        ds=(15*u,)*u+(21*u,)*u+(35*u,)*u
        assert peel(D,r,ds)[0]==ds
        assert old_lift(D,r,ds,None) is None
        word=two_columns(D,r,ds)
        assert word is not None
        replay(D,r,ds,word)
    for u in range(1,5):
        D,r=14*u,2*u
        ds=(15*u,)*u+(21*u,)*u+(35*u,)*u
        ans,_=match_exchanges(D,r,ds,None,D,2000)
        assert ans is None
    for u in range(1,101):
        D,r=14*u,2*u
        ds=(15*u,)*u+(37*u,)*u+(41*u,)*(2*u)
        assert sum(Q(D,d) for d in ds)<=r
        assert two_columns(D,r,ds) is not None
    print('two-column scale families: 200 replays; 4 exact one-column exclusions',flush=True)
    # The pair-exchange obstruction persists under scaling.  The first
    # compressed deadline-D outer class has all its second dates beyond
    # 2*52*u; every other outer date is later still.
    prototype=(52,73,73,73,74,110,116,120,122)
    visits=((40,76,126),(39,77,115),(4,75,118),(41,113,119),
            (38,112,116),(78,114,123),(1,3,117),(120,121,125),(2,122,124))
    D,r=37,4; c=D-r
    word=[None]*(3*(c+len(prototype)))
    for j,x in enumerate(range(r+1,D+1)):
        for day in (x,D+x,2*D+x): word[day-1]=j
    for j,ts in enumerate(visits,c):
        for day in ts:
            assert word[day-1] is None
            word[day-1]=j
    replay(D,r,prototype,word)
    periods=(D,)*c+prototype
    assert sum(Q(1,d) for d in periods)<=1
    for u in range(1,5):
        D,r=37*u,4*u
        ds=tuple(d*u for d in prototype for _ in range(u))
        assert peel(D,r,ds)[0]==ds
        data=base(D,r,ds)
        assert old_lift(D,r,ds,data) is None
        # Verify the exact compressed placement used in the analytic obstruction.
        where={j:[] for j in range(D,D-r+len(ds))}
        for day,j in enumerate(data[0],1):
            if j>=D: where[j].append(day)
        for i in range(u):
            assert where[D+i]==[36*u+i+1,67*u+i+1]
        assert all(ts[0]>68*u for j,ts in where.items() if j>=D+u)
        for cut in range(D+1):
            ans,_=match_exchanges(D,r,ds,data,cut,2000)
            assert ans is None
        replay(D,r,ds,[u*j+h for j in word for h in range(u)])
    print('scaled all-cut pair-exchange obstruction: 4 exact exclusions and full replays',flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--exhaustive',action='store_true')
    p.add_argument('--trials',type=int,default=1000)
    p.add_argument('--tight',type=int,default=500)
    p.add_argument('--boundary',type=int,default=10)
    p.add_argument('--max-r',type=int,default=8)
    p.add_argument('--budget',type=int,default=5000)
    p.add_argument('--all-cuts',action='store_true')
    args=p.parse_args()
    if not __debug__: raise SystemExit("run without -O")
    modes=[('boundary',boundaries(args.boundary)),('wide',random_profiles(args.trials,8128,False)),('tight',tight_profiles(args.tight,8130))]
    if args.exhaustive: modes=[(f'exhaustive {D} {r}',exhaustive_profiles(D,r)) for D,r in ((7,1),(8,1),(14,2),(15,2))]+modes
    regressions()
    for name,gen in modes:
        stats=Counter(); examples={}; start=monotonic()
        for D,r,ds in gen:
            if r<=args.max_r: attempt(D,r,ds,stats,examples,args.budget,args.all_cuts)
        print(name,dict(stats),f'{monotonic()-start:.2f}s',flush=True)
        for key,value in examples.items(): print(key,value[:5] if 'success' in key else value,flush=True)
    for D,r,ds in [(14,2,(18,41,48,48,48)),(21,3,(35,41,41,42,72,72,72)),(28,4,(44,44,45,45,96,96,96,96,96))]:
        stats=Counter(); examples={}
        attempt(D,r,ds,stats,examples,args.budget,True)
        print('regression',D,r,ds,dict(stats),flush=True)

if __name__=='__main__': main()
