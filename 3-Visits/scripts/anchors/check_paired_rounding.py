#!/usr/bin/env python3
"""Exact fractional pair allocation, prefix matching, and physical calendar replay.

This is a constructive regression for the paired augmentation theorem, not an
exhaustive search for 3-Visits at density 9/10.
"""
from fractions import Fraction as F
from collections import Counter
import random


def construct(counts):
    classes=sorted(counts.items())
    if not classes:
        return []
    sigma=sum((F(m,d) for d,m in classes), F(0))
    s=1-sigma
    assert all(s*d>=2*j-1 for j,(d,m) in enumerate(classes,1))
    T=3*classes[-1][0]
    extra=[F(0)]*(T+1)
    neighbors=[]
    units_by_class=[]
    for d,m in classes:
        row=[F(m,d) if t<=3*d else F(0) for t in range(1,T+1)]
        rest=F(1)
        for r in range(1,d+1):
            x=min(rest,s-extra[r],s-extra[r+d])
            assert x>=0
            extra[r]+=x;extra[r+d]+=x
            row[r-1]+=x;row[r+d-1]+=x
            rest-=x
            if not rest:break
        assert rest==0 and sum(row)==3*m+2
        assert sum(row[:d])==m+1
        pref=[F(0)]
        for x in row:pref.append(pref[-1]+x)
        for j in range(d+1):
            assert pref[j+d]-pref[j]==m+1
            assert pref[2*d+j]-pref[d+j]>=m
        # Bipartite graph from each unit mass interval to overlapping dates.
        local=[[] for _ in range(3*m+2)]
        for t,x in enumerate(row,1):
            if not x:continue
            lo,hi=pref[t-1],pref[t]
            for k in range(lo.numerator//lo.denominator, -(-hi.numerator//hi.denominator)):
                assert min(F(k+1),hi)>max(F(k),lo)
                local[k].append(t)
        units_by_class.append(list(range(len(neighbors),len(neighbors)+len(local))))
        neighbors+=local
    assert all(x<=s for x in extra)
    # Exact unit-segment matching: augment paths; all claimed schedules are replayed.
    owner={};date={}
    def augment(i,seen):
        for t in neighbors[i]:
            if t in seen:continue
            seen.add(t)
            if t not in owner or augment(owner[t],seen):
                owner[t]=i;date[i]=t
                return True
        return False
    for i in range(len(neighbors)):
        assert augment(i,set())
    triples=[]
    for (d,m),ids in zip(classes,units_by_class):
        S=sorted(date[i] for i in ids)
        assert len(S)==3*m+2 and len(set(S))==len(S)
        assert sum(t<=d for t in S)==m+1
        # Earliest 3m dates and latest-triple greedy theorem from class_dates.md.
        S=S[:3*m]
        for _ in range(m):
            t=S[-1]
            found=None
            for b in reversed(S[:-1]):
                if t-b>d:break
                for a in reversed(S):
                    if a>=b or a>d:continue
                    if b-a<=d:found=(a,b,t)
                    break
                if found:break
            assert found is not None, (d,m,S)
            for x in found:S.remove(x)
            triples.append((d,found))
        assert not S
    # Independent replay, including compaction of unused days.
    all_dates=sorted(t for _,ts in triples for t in ts)
    assert len(all_dates)==len(set(all_dates))==3*sum(counts.values())
    compact={t:i for i,t in enumerate(all_dates,1)}
    assert Counter(d for d,_ in triples)==Counter(counts)
    for d,ts in triples:
        a,b,c=(compact[t] for t in ts)
        assert 1<=a<b<c and max(a,b-a,c-b)<=d
    return triples


def main():
    rng=random.Random(20261212)
    checked=0
    for _ in range(300):
        ds=sorted(rng.sample(range(12,90),rng.randint(1,8)))
        counts={d:rng.randint(1,4) for d in ds}
        s=1-sum((F(m,d) for d,m in counts.items()),F(0))
        if all(s*d>=2*j-1 for j,d in enumerate(ds,1)):
            construct(counts);checked+=1
    # Example where the earlier uniform per-class augmentation fails, but the
    # paired theorem succeeds for exactly the same deadline classes.
    ds=[152]
    while len(ds)<27:ds.append((ds[-1]*1106+999)//1000)
    counts={d:1 for d in ds}
    s0=sum((F(1,d) for d in ds),F(0))
    B=max(F(2*j-1,d) for j,d in enumerate(ds,1))
    # Choose multiplicity of shortest deadline to reach the paired certificate limit.
    counts[ds[0]]+=int((1-B-s0)*ds[0])
    rho=sum((F(m,d) for d,m in counts.items()),F(0))
    assert rho+B<=1<rho+s0
    construct(counts);checked+=1
    print(f'{checked} exact matching and calendar replays passed')
    print('separating example:',len(ds),'classes,',sum(counts.values()),'tasks')
    print('density',float(rho),'uniform',float(rho+s0),'paired',float(rho+B))

if __name__=='__main__':main()
