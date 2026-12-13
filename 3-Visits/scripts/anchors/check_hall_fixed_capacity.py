#!/usr/bin/env python3
"""Exhaustive D=2 fixed-capacity escape and pivot-core diagnostics."""
import argparse
from collections import Counter, deque
from functools import lru_cache
from heapq import heappush, heappop
from itertools import combinations_with_replacement
from math import lcm
from random import Random

from hall_exchange_check import canonical, deficiency, windows
import check_hall_stratified_initialization as strata
import check_hall_supported_exchange as supported
from check_hall_pivot_coupling import table, dp


def match(ws, T, piv):
    """EDF on explicit slot copies. Return slots, occupied slot -> job."""
    slots = [t for t in range(1,T+1) for _ in range(1+piv.count(t))]
    jobs = sorted((l,r,i) for i,(l,r) in enumerate(ws)); q=[]; k=0; out={}
    for j,t in enumerate(slots):
        while k<len(jobs) and jobs[k][0]<=t:
            l,r,i=jobs[k]; heappush(q,(r,i)); k+=1
        while q and q[0][0]<t:heappop(q)
        if q:out[j]=heappop(q)[1]
    return slots,out


def full(ws,T,piv):
    return len(match(ws,T,piv)[1])==len(ws)


def closure(ws,slots,out,p):
    """None means a free slot is reachable; otherwise return tight dates."""
    start=slots.index(p); seen={start}; q=deque([start])
    while q:
        j=q.popleft()
        if j not in out:return None
        l,r=ws[out[j]]
        for k,t in enumerate(slots):
            if l<=t<=r and k not in seen:seen.add(k);q.append(k)
    dates={slots[j] for j in seen}
    assert seen=={j for j,t in enumerate(slots) if t in dates}
    return dates


def check_core(ds,x,piv):
    T=3*len(ds); ws=windows(ds,x); D=deficiency(ds,x)
    assert len(piv)==D
    slots,out=match(ws,T,piv); assert len(out)==T
    h=supported.hall_table(ds,x); cores={}
    for p in set(piv):
        K=closure(ws,slots,out,p); assert K is not None
        tight=[set(range(a,b+1)) for a in range(1,p+1) for b in range(p,T+1)
               if h[a][b]==sum(a<=t<=b for t in piv)]
        assert tight and K==set.intersection(*tight)
        assert K==set(range(min(K),max(K)+1))
        cores[p]=K
        c=list(piv);c.remove(p);c=tuple(c)
        assert not full(ws,T,c)
        for i in range(len(ds)):
            removed=set(range(3*i,3*i+3)); B=tuple(w for j,w in enumerate(ws) if j not in removed)
            active=any(set(range(l,r+1))<=K for l,r in ws[3*i:3*i+3])
            assert full(B,T,c)==active
            if not active:
                assert closure(ws,slots,{j:i for j,i in out.items() if i not in removed},p)==K
    assert set.union(*cores.values())==supported.core(ds,x)
    for p,K in cores.items():
        for q,L in cores.items():
            if q in K:assert L<=K
    return cores


def regression():
    ds=(4,5,5,6,6); x=(5,6,9,7,8); y=(5,6,7,8,9); z=(5,6,7,8,10); T=15
    assert supported.valid(ds,x) and deficiency(ds,x)==2
    for p in (1,2,3):
        c=(p,9); K=check_core(ds,x,c); assert K
        assert all(not full(windows(ds,v),T,c) for v in supported.neighbors(ds,x,False))
        assert y in set(supported.neighbors(ds,x,True)) and z in set(supported.neighbors(ds,y,False))
        assert [deficiency(ds,v) for v in (x,y,z)]==[2,2,1]
        assert all(full(windows(ds,v),T,c) for v in (x,y,z))
    assert full(windows(ds,(5,6,9,7,10)),T,(4,9))
    print('fixed-pivot relocation-only counterexample verified',flush=True)


def sample_cores(trials):
    rng=Random(283617); count=edges=unchanged=0
    for _ in range(trials):
        n=rng.randrange(3,10); ds=strata.sample(n,rng); x=[]; T=3*n
        for a,b in supported.domains(ds):
            free=[t for t in range(a,b+1) if t not in x]
            if not free:break
            x.append(rng.choice(free))
        if len(x)!=n:continue
        x=canonical(ds,tuple(x)); D=deficiency(ds,x)
        if D==0:continue
        c=dp(table(windows(ds,x),T),T)[1]; cores=check_core(ds,x,c); count+=1
        ns=sorted(set(supported.neighbors(ds,x))); rng.shuffle(ns)
        for y in ns[:10]:
            if not full(windows(ds,y),T,c):continue
            edges+=1; rem=set(zip(ds,x))-set(zip(ds,y)); ws=windows(ds,x)
            v=windows(ds,y); slots,out=match(v,T,c)
            for p,K in cores.items():
                active=any(pair in rem and any(set(range(l,r+1))<=K for l,r in ws[3*i:3*i+3])
                           for i,pair in enumerate(zip(ds,x)))
                if not active:
                    assert closure(v,slots,out,p)==K; unchanged+=1
    print('pivot core samples',count,'safe edges',edges,'inactive pivot checks',unchanged,flush=True)


@lru_cache(None)
def masks(T):
    ps=list(combinations_with_replacement(range(1,T+1),2)); m={}
    for a in range(1,T+1):
        for b in range(a,T+1):
            m[a,b,1]=sum(1<<i for i,(p,q) in enumerate(ps) if a<=p<=b or a<=q<=b)
            m[a,b,2]=sum(1<<i for i,(p,q) in enumerate(ps) if a<=p<=q<=b)
    return ps,m,(1<<len(ps))-1


def states(ds):
    dom=supported.domains(ds)
    def rec(x,used):
        i=len(x)
        if i==len(ds):yield x;return
        a,b=dom[i]
        if i and ds[i-1]==ds[i]:a=max(a,x[-1]+1)
        for t in range(a,b+1):
            if not used>>t&1:yield from rec(x+(t,),used|1<<t)
    yield from rec((),0)


def solve(ds,swaps=True,active_only=False):
    T=3*len(ds); ps,mask,allmask=masks(T)
    vals={x:deficiency(ds,x) for x in states(ds)}
    if 2 not in vals.values():return len(vals),Counter(),None,None
    feasible={}
    for x,D in vals.items():
        if D>2:continue
        if D==0:feasible[x]=allmask;continue
        h=supported.hall_table(ds,x); m=allmask
        for a in range(1,T+1):
            for b in range(a,T+1):
                z=h[a][b]
                if z>0:
                    assert z<=2
                    m&=mask[a,b,z]
        assert m
        feasible[x]=m
    if active_only:
        active={}
        for x in feasible:
            if vals[x]!=2:continue
            K=supported.core(ds,x); ws=windows(ds,x)
            active[x]={pair for i,pair in enumerate(zip(ds,x))
                       if any(set(range(l,r+1))<=K for l,r in ws[3*i:3*i+3])}
    # Reverse reachability, with one bit per fixed capacity certificate.
    good={x:m if vals[x]<=1 else 0 for x,m in feasible.items()}
    queue=deque(x for x,m in good.items() if m); inq=set(queue)
    while queue:
        x=queue.popleft(); inq.remove(x); g=good[x]
        for y in supported.neighbors(ds,x,swaps):
            if vals[y]!=2:continue
            if active_only and not (active[y]-set(zip(ds,x))):continue
            h=(g&feasible[y])|good[y]
            if h!=good[y]:
                good[y]=h
                if y not in inq:queue.append(y);inq.add(y)
    stats=Counter(); bad=partial=None
    for x,D in vals.items():
        if D!=2:continue
        f,g=feasible[x],good[x]
        stats['states']+=1;stats['certs']+=f.bit_count();stats['good']+=g.bit_count()
        if g==f:stats['all']+=1
        elif g:
            stats['some']+=1
            if partial is None:partial=(ds,x,[p for i,p in enumerate(ps) if (f&~g)>>i&1])
        else:
            stats['none']+=1
            if bad is None:bad=(ds,x,[p for i,p in enumerate(ps) if f>>i&1])
    return len(vals),stats,bad,partial


def profiles(n,cap):
    den=lcm(*range(1,cap+1)); w=[0]+[den//d for d in range(1,cap+1)]
    return (ds for ds in combinations_with_replacement(range(1,cap+1),n)
            if sum(w[d] for d in ds)<=den)


def main():
    p=argparse.ArgumentParser();p.add_argument('--max-n',type=int,default=5)
    p.add_argument('--moves',action='store_true');p.add_argument('--active',action='store_true')
    p.add_argument('--samples',type=int,default=500);args=p.parse_args()
    regression();sample_cores(args.samples)
    for n in range(2,args.max_n+1):
        count=total=0;stats=Counter();partial=bad=None
        for ds in profiles(n,3*n-2):
            count+=1;N,c,b,q=solve(ds,not args.moves,args.active);total+=N;stats.update(c)
            if b and bad is None:bad=b;print('no certificate escapes',b,flush=True)
            if q and partial is None:partial=q;print('some certificates fail',q,flush=True)
        print(n,count,total,dict(stats),flush=True)


if __name__=='__main__':main()
