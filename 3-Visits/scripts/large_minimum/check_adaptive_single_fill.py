"""Exact checks for adaptive_single_cutoff.md; no QE or full rank sweep."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import ceil, floor, lcm
from random import Random


def split_two(values, n0, eta):
    N = len(values); n1 = N-n0
    S = sum(values)-n1
    assert S >= eta*N/2 and max(values)-min(values) <= eta*N/8
    order = sorted(range(N), key=values.__getitem__)
    g0, g1 = set(order[:n0]), set(order[n0:])
    goal = eta*n0/4
    before = sum(values[i] for i in g0)
    mode = 'stationary or initially adequate'
    if before < goal:
        mode = 'exchange'
        for lo, hi in zip(order[:n0], reversed(order[n0:])):
            g0.remove(lo); g1.remove(hi); g0.add(hi); g1.add(lo)
            before += values[hi]-values[lo]
            if before >= goal:
                break
        assert before >= goal
    assert g0.isdisjoint(g1) and g0 | g1 == set(range(N))
    assert len(g0)==n0 and len(g1)==n1
    for group,charge in ((g0,0),(g1,1)):
        w=[values[i]-charge for i in group]
        assert all(v>=0 for v in w) or sum(w)>=eta*len(w)/4
    return mode


def allocation_cases():
    counts=Counter()
    for n in range(1,11):
        for values in combinations_with_replacement(range(-2,4),n):
            for n0 in range(n+1):
                S=sum(values)-(n-n0)
                eta=F(2*S,n)
                if eta>0 and max(values)-min(values)<=eta*n/8:
                    counts[split_two(values,n0,eta)]+=1
    rng=Random(20261212)
    for _ in range(250):
        n=rng.randint(200,1500); values=[rng.randint(-3,5) for _ in range(n)]
        for n0 in (0,1,n//10,n//2,n-1,n):
            eta=min(F(1,10),F(2*(sum(values)-(n-n0)),n))
            if eta>0 and max(values)-min(values)<=eta*n/8:
                counts[split_two(values,n0,eta)]+=1
    assert counts['exchange']>0
    return counts


def native_word(deficits, c, kappa):
    n=len(deficits); assert n and deficits==sorted(deficits,reverse=True)
    assert sum(deficits)<=1-kappa and all(0<b<=1-c for b in deficits)
    J=10*(n+5); A=J+1; lam=min(c,kappa)/1000
    zeta=kappa/64; step=zeta/(n+1)
    rows=[defaultdict(list) for _ in range(3)]
    rows[0][F(0)]=[0,0,0]
    cuts={F(0),F(1)}
    if n>1:
        x=[zeta]
        for b in deficits[1:]: x.append(x[-1]+b+step)
        a=1-deficits[1]-zeta
        assert 0<x[0]<x[-1]<a<1
        cuts.update(x); cuts.add(a)
        for i in range(1,n):
            rows[0][x[i]].append(i); rows[1][x[i-1]].append(i)
            if i==1: rows[1][a].append(i)
            else: rows[2][x[i-2]].append(i)
    rows[0][F(1)]=['C1','C2','P']
    rows[1][F(1)]=['P','C1','C2']
    rows[2][F(1)]=['P','C1','C2']
    cuts=sorted(cuts)
    assert all(b-a>=lam/A for a,b in zip(cuts,cuts[1:]))
    assert max(len(cuts)-1,sum(len(w) for row in rows for w in row.values()),n+3)<=J
    # Compute actual dates without expanding the huge free-rank list.
    eta=min(F(1,100),sum(deficits)/4); K=10
    FF=10**7*(K+1)**2/(eta*lam)
    N=ceil(max(FF*A**3,2*FF*A*(K+2)))
    mod=lcm(*(b.denominator for b in deficits)); N=ceil(F(N,mod))*mod
    M=N-n-3; dates=defaultdict(list); ref=defaultdict(list)
    first=[[] for _ in range(3)]; base=0; fixed=0
    for r,row in enumerate(rows):
        for j,t in enumerate(cuts):
            rank=floor(M*t)
            for label in row.get(t,[]):
                fixed+=1
                dates[label].append(base+rank+fixed)
                ref[label].append(r+t)
            if j<len(cuts)-1:
                assert floor(M*cuts[j+1])>rank
                first[r].append(base+rank+fixed+1)
        base+=M
    assert base+fixed==3*N
    assert set(dates)==set(range(n))|{'C1','C2','P'}
    for i,b in enumerate(deficits):
        ds,rs=dates[i],ref[i]; assert len(ds)==len(rs)==3
        assert all(0<q-p<=N*(1-b) for p,q in zip([0]+ds,ds))
        assert all(q-p<=1-b-lam/A for p,q in zip([0]+rs,rs))
    for j in range(len(cuts)-1):
        assert first[1][j]-first[0][j]<=N
        assert first[2][j]-first[1][j]<=N
    last=first[0][-1]+M-floor(M*cuts[-2])-1
    assert last<=N+1
    if n>1:
        assert dates['C1']==[N,2*N+1,3*N-1]
        assert dates['C2']==[N+1,2*N+2,3*N]
        assert dates['P']==[N+2,2*N,3*N-2]
    for label,off in [('C1',1),('C2',1),('P',2)]:
        ds=dates[label]; assert len(ds)==3
        assert all(0<q-p<=N+off for p,q in zip([0]+ds,ds))
    P=sum(b/(1-b) for b in deficits)
    assert P>=sum(deficits)>=4*eta


def word_cases():
    rng=Random(123412); c=F(1,50); kappa=F(1,100); counts=Counter()
    for bs in ([F(49,50)],[F(49,100),F(49,100)],
               [F(1,10**12)]*2,[F(1,1000)]*50,[F(99,200),F(1,1000)]):
        native_word(bs,c,kappa); counts['fixed']+=1
    for _ in range(120):
        n=rng.randint(1,80); raw=[rng.randint(1,10000) for _ in range(n)]
        mass=F(rng.randint(1,98),100)
        bs=sorted([mass*F(v,sum(raw)) for v in raw],reverse=True)
        native_word(bs,c,kappa); counts['random']+=1
    return counts


def size_cases():
    rng=Random(2026)
    for _ in range(200):
        K=rng.randint(2,10**6); J=rng.randint(1,1000); W=rng.randint(1,10**6)
        eta=F(1,10**rng.randint(1,15)); lam=F(1,10**rng.randint(1,15))
        A=J+1; FF=10**7*(K+1)**2/(eta*lam)
        N=ceil(max(FF*A*W,FF*A**3)); s=W+K+2
        assert K*W+(K+1)*J<eta*N/2
        assert s+2*J<eta*N/(4*(K+1))
        assert K*(W+J+2*s+6*A*A)<eta*N/2
        assert (N-J)*lam/A-1-4*A-s>=lam*N/(4*A)
        assert N*lam/A>12*J+8+K
        assert W+K<eta*N/8
        assert eta*lam*N/(16*A)-(W+K)>12*(K+1)*(W+K+1)
    return 200


if __name__=='__main__':
    print('Two-charge allocations:',dict(allocation_cases()))
    print('Linear-size inequalities:',size_cases())
    print('Native fast fixed-slot words:',dict(word_cases()))
