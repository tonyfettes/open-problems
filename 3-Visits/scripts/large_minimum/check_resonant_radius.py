"""Exact checks of the explicit type-4 grids, independent of the scalar guards."""
from fractions import Fraction as Q
from math import lcm
from collections import Counter


def centers(budget, last=Q(0)):
    for m in range(1, budget+1):
        for k in range(m+1, 2*m+1):
            a = Q(m,k)
            if a > last:
                yield ((m,k),)
                for tail in centers(budget-m, a):
                    yield ((m,k),) + tail


def grid(groups, mode):
    n = sum(m for m,k in groups)
    K = sum(k for m,k in groups)
    h0 = (len(groups)+1)*lcm(*(k for m,k in groups))
    eps = Q(1,1000*(n+1)*h0)
    boundary = None if mode == 'high' else len(groups)-1
    phases = {Q(0), Q(1)}
    events = [Q(0)]*3
    for j,(m,k) in enumerate(groups):
        a = Q(m,k)
        o = Q(1,k) if j == boundary else Q(j+1,h0)
        assert 0 < o <= Q(1,k) and (j or o+a < 1)
        block = {(o+Q(i,k))%1 for i in range(k)}
        assert not (block & (phases-{0,1}))
        phases.update(block)
        for i in range(m):
            if j==i==0:
                continue
            f = o+Q(i,k)
            if f+a==1:
                assert j==boundary
                if mode=='pin':
                    assert i==m-1 and a==Q(1,2)
                    times = [a,Q(1),1+a-eps]
                else:
                    times = [f+eps,Q(1),1+a-eps]
            else:
                times = [f-eps,f+a-2*eps,f+2*a-3*eps]
            for u,(x,y) in enumerate(zip([0]+times,times)):
                assert 0 < y-x < a or (mode=='pin' and f+a==1 and u<2 and y-x==a)
            events.extend(times)
    assert len(events)==3*n and sum(t<1 for t in events)==K+(mode=='high')
    assert events.count(1)==int(mode!='high')
    assert max(events)<3
    intervals = [(max(0,t-4*eps),min(1,t+4*eps)) for t in sorted(phases)]
    assert all(b<c for (_,b),(c,_) in zip(intervals,intervals[1:]))
    assert sum(b-a for a,b in intervals)<Q(1,4)
    cuts = sorted({t%1 for t in events}|{x for ab in intervals for x in ab})
    for left,right in zip(cuts,cuts[1:]):
        x = (left+right)/2
        protected = any(a<x<b for a,b in intervals)
        for row in (0,1):
            count = sum(row+x<t<row+x+1 for t in events)
            assert count<=K-1+protected, (groups, mode, x, row, count)
    if mode=='pin':
        u = sum(t<Q(1,2) for t in events)
        for h in (100*h0*1000*(n+1)**2,100*h0*1000*(n+1)**2+1):
            D = h+K
            ranks = [int(h*x) for x in cuts]
            mid = cuts.index(Q(1,2))
            s = (D+1)//2-u-1
            assert abs(s-ranks[mid])<=5*(n+1)
            ranks[mid] = s
            assert all(a<b for a,b in zip(ranks,ranks[1:]))
            assert s+u+1==(D+1)//2 and D+1-(s+u+1)<=(D+2)//2
    if mode=='high':
        assert all(sum(r<t<r+1 for t in events)<=K for r in (1,2))


def frame(n):
    a = Q(n,n+1)
    d = 1-a
    e = d/100
    x = [d/2+e+i*(d+e/n) for i in range(n)]
    y = 1-d/2-e
    assert 0<x[0]<x[-1]<y<1
    for i in range(1,n):
        t = [0,x[i],1+x[i-1],1+y if i==1 else 2+x[i-2]]
        assert all(0<v-u<=a-e/n for u,v in zip(t,t[1:]))
    cuts = [0]+x+[y,1]
    for t in cuts[:-1]:
        counts = [sum(v<=t for v in row) for row in (x[1:],x[:-1]+[y],x[:-2])]
        assert counts[1]-counts[0]<=1 and counts[2]<=counts[1]
    N = 100*n
    free = N-n-3
    assert 3+free+n-1==N-1
    assert N+2+free+n==2*N-1
    assert 2*N+2+free+n-2==3*N-3
    for d,t in [(N+1,[0,N,2*N+1,3*N-1]),(N+1,[0,N+1,2*N+2,3*N]),
                (N+2,[0,N+2,2*N,3*N-2])]:
        assert all(0<v-u<=d for u,v in zip(t,t[1:]))


if __name__=='__main__':
    checked = Counter()
    for groups in centers(9):
        if len(groups)>1:
            modes = ['multi']
        else:
            m,k = groups[0]
            if m==1:
                continue
            if k==m+1:
                frame(m)
                checked['frame']+=1
                continue
            modes = ['high','pin'] if k==2*m else ['boundary']
        for mode in modes:
            grid(groups,mode)
            checked[mode]+=1
    print('Through 9 head labels:',dict(checked))
    for m in range(10,51):
        frame(m)
    print('Additional one-extra-column frames through 50 labels passed.')
