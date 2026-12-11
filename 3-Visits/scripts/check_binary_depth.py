from fractions import Fraction as F
from random import Random
from collections import Counter

rng=Random(20261211)
delta=F(1,1000)
tau=delta*delta/100

def place(weights, rich, t):
    # weights are in (0,1), in descending order, alpha=2/(2+weight)
    ws=sorted(weights, reverse=True)
    al=[2/(2+w) for w in ws]
    S=sum(ws,F(0)); d=sum((a*w for a,w in zip(al,ws)),F(0))
    mu=delta/2 if rich=='M' else F(0)
    u0=1-t
    if rich=='A':
        assert S-d>=2*delta*delta
        assert sum(w>=2*delta for w in ws)>=int(S)+2
        witnesses=[a for a,w in zip(al,ws) if w>=2*delta]
        assert witnesses[-1]-witnesses[0]>=delta
    if not ws:
        assert rich=='M'
        return 'M-empty'
    if rich=='M':
        r=int(S+tau)
        if r>=1:
            mode='M-root'; lists=r+1; delay=u0
        elif d+tau/2<=t:
            mode='M-disjoint'; r=0; lists=0; delay=d+u0
        else:
            assert t<1
            mode='M-spare'; r=1; lists=2; delay=0
    elif S<=1+tau:
        if d+tau/2<=t:
            mode='A-disjoint'; r=0; lists=0; delay=d+u0
        else:
            assert t<1
            mode='A-spare'; r=1; lists=2; delay=0
    else:
        mode='A-root'; r=int(S-tau); lists=3*r; delay=u0
        assert r>=1
    assert S+mu+u0-r-delay>=tau, (mode,S,d,t)
    if 'disjoint' in mode:
        total=F(0)
        for a,w in zip(al,ws):
            total+=a*w
            assert a-total>=tau/2, (mode,a,total)
        assert t-d>=tau/2
    else:
        assert 1<=r<=len(ws) and lists<=3*r
        if 'spare' in mode: assert lists+1<=3*r
        loads=[F(0)]*lists
        for w in ws[r:]:
            k=min(range(lists),key=lambda i:loads[i]);loads[k]+=w
        assert max(loads)<=1-tau/(max(r+1,1)), (mode,S,r,max(loads))
    return mode

counts=Counter()
for _ in range(20000):
    n=rng.randrange(0,41)
    # mixture of broad, almost-equal, near-integer, and small weights
    kind=rng.randrange(4)
    if kind==0: ws=[F(rng.randrange(1,999),1000) for _ in range(n)]
    elif kind==1: ws=[F(rng.randrange(1,100),1000) for _ in range(n)]
    elif kind==2:
        ws=[F(rng.randrange(900,1000),1000) for _ in range(n)]
    else:
        ws=[F(1,max(n,2)) for _ in range(n)]
        if n>2: ws[0]+=F(1,10**9);ws[1]-=F(1,10**9)
    t=F(1) if rng.randrange(3)==0 else F(rng.randrange(1,1000),1000)
    counts[place(ws,'M',t)]+=1
    if ws:
        S=sum(ws,F(0));witnesses=[2/(2+w) for w in ws if w>=2*delta]
        if len(witnesses)>=int(S)+2 and max(witnesses)-min(witnesses)>=delta:
            counts[place(ws,'A',t)]+=1
# Target the short-list boundary and the spare-root branches.
for ws in ([F(1,2),F(1,2)], [F(1,4),F(1,2)], [F(1,5),F(2,5),F(2,5)], [F(999,1000),F(999,1000),F(1,100),F(2,100)]):
    for t in (F(1),F(1,100),F(1,2),F(999,1000)):
        counts[place(ws,'M',t)]+=1
        S=sum(ws,F(0)); w=[2/(2+x) for x in ws if x>=2*delta]
        if len(w)>=int(S)+2 and max(w)-min(w)>=delta:
            counts[place(ws,'A',t)]+=1
print(sum(counts.values()), 'exact rational tests:', dict(sorted(counts.items())))
