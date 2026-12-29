"""Exact checks of the explicit type-4 grids, independent of the scalar guards."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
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
    B = 10**6*(2*n+1); h0 = B**3
    eps = Q(1,B**4)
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
        assert right-left >= eps
        x = (left+right)/2
        protected = any(a<x<b for a,b in intervals)
        for row in (0,1):
            count = sum(row+x<t<row+x+1 for t in events)
            assert count<=K-1+protected, (groups, mode, x, row, count)
    if mode=='pin':
        u = sum(t<Q(1,2) for t in events)
        for h in (B**8,B**8+1):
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


def carry(a,links,s):
    x=[s]
    counts=[]
    for b in links:
        t,y=divmod(1+x[-1],b)
        assert t>=1
        counts.append(t)
        x.append(y)
    G=1/a-1+sum(1/b-t for b,t in zip(links,counts))
    identity=1/a-1-s/links[0]+x[-1]/links[-1]
    identity+=sum(y*(1/b-1/d) for y,b,d in zip(x[1:],links,links[1:]))
    assert identity==G
    return G,x,counts


def inverse(fast):
    p=len(fast)
    B=10**6*(2*p+1)
    z=Q(1,B)
    c=Q(1,50)
    delta=z**50
    omega=delta*c/1000
    e=min(omega/100,delta*c*c/1000,delta/(100000*(p+1)))
    a=fast[0]
    early=a<Q(1,2)+4*omega
    s=(0 if early else 1-a)+omega
    u=list(fast)+[Q(1)]*2
    G,x,counts=carry(a,[b-e/(p+3) for b in u[1:]],s)
    if G-x[-1]-early>=delta:
        return 'surplus'
    start=0
    for i in range(len(u)-1):
        if u[i+1]-u[i]<=z**24:
            continue
        assert x[i]<4*z**26
        size=i-start+1
        k=sum(counts[max(start-1,0):i])+((1+early) if start==0 else 0)
        assert size<k<=2*size
        assert all(abs(v-Q(size,k))<z**21 for v in u[start:i+1])
        start=i+1
    assert all(1-v<z**23 for v in u[start:])
    return 'cluster'


def replay_shift(s,z0,x,t,original,rates,o,k,y):
    # One free rank on each open interval.  Count actual slots, including
    # idle cells, to avoid assuming the return-shift formulas under test.
    from bisect import bisect_left
    z=1-2*z0**9
    columns=[]
    for i,b in enumerate(original):
        columns.extend(x[i+1]+j*(b-z0**16) for j in range(t[i]))
    assert 0<min(columns)<=max(columns)<1
    # Delete by index rather than by phase in case distinct columns coincide.
    assert columns[-2:]==x[-2:]
    events=[[Q(0),s,z]+columns, [s,z]+columns[:-1], [s]+columns[:-2]]
    slow=[]
    for r in rates:
        o=(o+r)%1
        assert o
        slow.extend(min(3,(o+j)/r) for j in range(3))
    cuts=sorted({0,1,y,*columns,s,z,*(v%1 for v in slow)})
    probes=[(l+r)/2 for l,r in zip(cuts,cuts[1:])]
    H=len(probes)+1+len(columns)+1  # free ranks, guard, columns, horizon shift
    slots=[]
    for i,row in enumerate(events):
        dates=[i+u for u in row]+[v for v in slow if i<=v<i+1]
        dates.sort()
        slots.append(dates)
    assert len(slots[0])<=len(columns)+3+k
    assert len(slots[0])+len(probes)<=H+k+1
    slow.sort()
    total=0
    for l,r,u in zip(cuts,cuts[1:],probes):
        shifts=[bisect_left(row,i+u) for i,row in enumerate(slots)]
        charge=k+1-int(u>x[-1])+int(u>y)
        for i in (0,1):
            gap=len(probes)+1+len(slots[i])+shifts[i+1]-shifts[i]
            assert gap<=H+charge
        total+=(r-l)*charge
    assert charge<=k+1 and total==x[-1]+k+1-y


def mixed(groups,slow):
    fast=[Q(m,k) for m,k in groups for _ in range(m)]
    B=10**6*(2*(len(fast)+len(slow)+2)+1)
    z=Q(1,B)
    w=max(slow)
    R=sum(slow)
    shifted=w>1-z or abs(R-round(R))<=z**3
    early=not shifted and fast[0]==Q(1,2)
    a=fast[0]
    d=z**9
    s=(0 if early else 1-a)+(-d if shifted else d)
    original=fast[1:]+[Q(1)]*4
    _,x,t=carry(a,[b-z**16 for b in original],s)
    G=1/a-1+sum(1/b-j for b,j in zip(original,t))
    assert G==int(shifted or early) and t[-2:]==[1,1]
    assert abs(x[-1]-(a-d if shifted else d))<z**15
    left=list(slow)
    if shifted:
        left.remove(w)
    k,y=0,Q(1)
    if left:
        u=1+z**22
        if (u*sum(left)).denominator==1:
            u+=z**22
        sigma=u*sum(left)
        k=sigma//1
        v=1-(sigma-k)
        p1=max(left)*u
        o=v-min(v*(1-p1)/2,p1*z**10/2)
        assert 0<p1*v<=o<v<1
        y=min(1,o/p1)
    if shifted:
        replay_shift(s,z,x,t,original,[u*b for b in sorted(left,reverse=True)],o if left else 0,k,y)
    budget=G+R-shifted
    assert min(budget-(x[-1]+k+1-y),budget-k-early)>z**6
    return 'guard' if shifted else 'ordinary'


if __name__=='__main__':
    table=Counter()
    vals=[Q(1,50),Q(1,3),Q(1,2),Q(2,3),Q(3,4),Q(4,5),Q(5,6),1-Q(1,10**200)]
    for n in range(1,7):
        for a in combinations_with_replacement(vals,n):
            table[inverse(a)]+=1
    for groups in centers(8):
        a=[Q(m,k) for m,k in groups for _ in range(m)]
        for sign in (-1,0,1):
            table[inverse([v+sign*Q(1,10**500) for v in a])]+=1
        for rates in ([Q(1,2)]*2,[Q(1,2)],[Q(1,100)], [1-Q(1,10**15)],
                      [Q(3,5),Q(2,5)-Q(1,10**60)], [Q(3,5),Q(2,5)+Q(1,10**60)],
                      [Q(4,5),Q(4,5)], [1-Q(1,10**15),Q(1,3)]):
            table[mixed(groups,rates)]+=1
    print('Carry and lattice budget checks:',dict(table))
