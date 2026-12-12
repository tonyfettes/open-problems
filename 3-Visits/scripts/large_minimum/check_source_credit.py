"""Exact rational regressions for source_credit_binary.md.

Check the residual scalar budgets and separated native-deficit phase words,
including words rejected by the old positive-net-gain predicate. No QE or
physical ordinary-rank sweep is performed.
"""
from fractions import Fraction as F
from math import ceil, lcm
from random import Random
from collections import Counter
from check_binary_phase_certificate import Word, TAIL, delay_length, wait_slacks


def budget_cases():
    rng = Random(20261212)
    counts = Counter()
    for _ in range(600):
        d = F(1, rng.randint(4, 1000)); K = rng.randint(10, 1000)
        lam = F(1, 10**rng.randint(1, 15)); Q = max(10, K, 1/d)
        n = rng.randint(1, 100); W = rng.randint(2, 10000)
        D = n*(W+1)+n*n+1; h = ceil(Q**30*D/lam)
        r = ceil(d*h); m = h-r; parity = rng.randrange(2)
        assert m >= d*h and r >= d*h
        L = F(rng.randint(0, 1000), 1000)
        G = max(-d/100, L-d/8) + F(rng.randrange(0, 100), 1000)*d
        k = rng.randint(1, K); a = d/4
        assert G >= -d/100 and G-L >= -d/8
        # For the long source choose the least r allowed by the extra tangent
        # inequality; skip combinations incompatible with the actual r.
        for short in (True, False):
            if not short and r*k < parity*m+G*h-Q**3*(W+1):
                continue
            delayed = min(h, floor_frac(L*h)+4*n+4*k+4)
            T = parity*m+G*h+(1 if short else 2*k)*r-2*Q**10*D
            charge = delayed+parity*m if short else 2*delayed
            assert T-charge >= a*h
            theta = a/(32*K); omega = a*theta/16
            assert 3*W+3*K+4 < omega*h
            assert omega*lam*h/(4*n)-(3*W+3*K+4) > 80*(3*K+2)*(2*W+2)
            counts['short' if short else 'long'] += 1
    assert all(counts[x]>0 for x in ('short','long'))
    return counts


def floor_frac(x):
    return x.numerator//x.denominator


def native_word(tagged, d):
    n = len(tagged); u = 10*(n+1); s = d/32; lam = s/4
    A = sorted((i for i,(t,a) in enumerate(tagged) if t==1), key=lambda i:tagged[i][1])
    M = [i for i,(t,a) in enumerate(tagged) if t==2]
    S = sum((2/tagged[i][1]-2 for i in A), F(0))
    assert S<=F(1,2) and n>0
    assert all(F(7*t,8)<=a<t for t,a in tagged)
    w = Word(); y = F(1,32); prev = None
    for i in A:
        x = y+2*(1-tagged[i][1]); left = w.point('I',y)
        right = w.point('X',x); mid = w.point('Y',(x+y)/2)
        w.cancels.add(right)
        if prev is not None: w.ties.append((prev,left))
        w.dates(i,(0,right),(1,mid),(2,left)); prev=right; y=x
    for i in M:
        w.dates(i,(1,w.point('Y',F(1,2))),TAIL,TAIL)
    w.spread(s,u)
    # Independent structural and visit checks, without imposing G-L>0.
    assert w.J()==sum(2//t for t,a in tagged) and len(w.phases)<=u
    z=[F(0),*sorted(w.phases),F(1)]
    assert all(b-a>2*lam/u for a,b in zip(z,z[1:]))
    assert set(w.visits)==set(range(n))
    used=set(); tails=0
    for i,vs in w.visits.items():
        assert len(vs)==3; last=F(0)
        for row,p in vs:
            if row==3:
                assert p is None; tails+=1
            else:
                assert (row,p) not in used and not(row==2 and p in w.cancels)
                assert (w.kinds[p],row) in (('X',0),('X',2),('Y',1),('I',2))
                used.add((row,p))
            date=w.date((row,p)); assert date>=last and (date>last or row==3)
            last=date
    assert tails<=u and all((2,i) in used for i,k in enumerate(w.kinds) if k=='I')
    assert min(wait_slacks(w,[a for t,a in tagged]))>2*lam/u
    L=delay_length(w); G=sum(2/a for t,a in tagged)-w.J()
    assert G>0 and G-L>=-s and G-L>-d/8
    return G,L,lam,u


def native_cases():
    rng=Random(20261212); counts=Counter(); C=4; K=100*(100*(C+1)+C+1)
    fixtures=[[(1,1-F(1,10**12))], [(2,2-F(1,10**12))],
              [(1,F(7,8)),(1,F(19,20)),(2,F(7,4))]]
    for _ in range(60):
        n=rng.randint(1,20)
        fixtures.append([(t:=rng.choice((1,2)),t-F(rng.randint(1,20),100*n)) for i in range(n)])
    for tagged in fixtures:
        d=F(1,10); Q=max(100,K,1/d); G,L,lam,u=native_word(tagged,d)
        # Exact native charge: choose a physical integer g divisible by every
        # denominator. Head restoration changes neither H=2g nor the gain.
        Z=lam/(200*u*Q**30)
        g=ceil(4*Q**30*(u*(C+4)+u*u+1)/lam)
        mod=lcm(*(a.denominator for t,a in tagged)); g=ceil(F(g,mod))*mod
        W=ceil(g*Z+C+1); D=u*(W+1)+u*u+1
        assert g>=Q**30*D/lam
        physical=[int(g*a) for t,a in tagged]
        assert all(F(e,g)==a for e,(t,a) in zip(physical,tagged))
        assert sum(F(2*g,e) for e in physical)-sum(2//t for t,a in tagged)==G
        counts['old net gain nonpositive' if G<=L else 'old net gain positive']+=1
    assert counts['old net gain nonpositive']>0
    return counts


if __name__=='__main__':
    print('Source budget fixtures:', dict(budget_cases()))
    print('Native phase-word fixtures:', dict(native_cases()))
