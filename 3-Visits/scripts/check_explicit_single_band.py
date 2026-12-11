"""Exact-rational regression for the separated-witness single-band cutoff.

Build a complete fixed-slot word (idle columns included), perturb its cuts,
and check integer dates at a compressed, arbitrarily large physical scale.
This is not QE, an exhaustive profile cover, or an ordinary-rank sweep.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import ceil, floor


def pack(points, step, Q):
    """Points are (phase, unique ID); input order breaks ties."""
    d = step / (100 * Q)
    ordered = sorted(enumerate(points), key=lambda t: (t[1][0], t[0]))
    result, z = {}, F(0)
    for i, (_, (x, key)) in enumerate(ordered, 1):
        z = max(x, z + d)
        y = min(z, 1 - (len(points) + 1 - i) * d)
        assert abs(y - x) <= Q * d
        result[key] = y
    zs = [F(0), *result.values(), F(1)]
    assert all(b-a >= d for a,b in zip(zs,zs[1:]))
    return result


def seed_for(periods, lo, hi):
    # Track open seed intervals and affine remainder = seed + offset.
    # Split at every floor boundary; reject carries on the last two steps.
    states = [(lo, hi, F(0))]
    for i,a in enumerate(periods):
        nxt = []
        for l,r,o in states:
            for t in range(floor((1+l+o)/a), floor((1+r+o)/a)+1):
                if i >= len(periods)-2 and t != 1:
                    continue
                L, R = max(l,t*a-1-o), min(r,(t+1)*a-1-o)
                if L < R:
                    nxt.append((L,R,o+1-t*a))
        states = nxt
        assert states, 'no seed interval'
    l,r,_ = states[0]
    return (l+r)/2


def build(head, C, delta):
    c = F(1,50); n = len(head); Dlt = delta**2
    M = ceil(2*(C+3)/c); kappa = Dlt/(1000*(C+1))
    omega = Dlt*c/1000
    e = min(omega/100,Dlt*c*c/1000,kappa/100); step = e/(n+3)
    Q = 2*M+3*C+10
    assert sum(abs(a-1) for a in head) <= C and sum(a>1 for a in head)<=C
    assert all(c<=a<=100 for a in head)
    root = min(head); rest = list(head); rest.remove(root)
    fast = sorted(a for a in rest if a<=1+kappa)
    slow = sorted(a for a in rest if a>1+kappa)
    witness = sorted(set(a for a in fast if a<=1-delta))
    # Greedily select a delta-separated subsequence.
    sep=[]
    for a in witness:
        if not sep or a-sep[-1]>=delta: sep.append(a)
    assert len(sep)>=M+2
    truth=[*fast,F(1),F(1)]
    periods=[min(a,F(1))-step for a in truth]
    early=root<F(1,2)+4*omega
    lo,hi=(omega,2*omega) if early else (1-root+omega,1-root+2*omega)
    assert 0<lo<hi<periods[0]
    s=seed_for(periods,lo,hi)
    points=[(s,'seed')]; old=s; xs=[]; carries=[]; cells={}; columns=[]
    pred=[(0,'seed'),(0,'seed2')]
    for i,a in enumerate(periods):
        t=floor((1+old)/a); x=1+old-t*a
        assert t>=1 and 0<x<a
        own=[]
        for j in range(t):
            key=(i,j); p=x+j*a
            assert 0<p<1
            points.append((p,key)); columns.append(key); own.append((0,key))
        visits=own[:3]+[(r+1,key) for r,key in pred[:max(0,3-t)]]
        assert len(visits)==3 and all(r<3 for r,key in visits)
        for cell in visits:
            assert cell not in cells
            cells[cell]=('fast',i)
        pred=visits; old=x; xs.append(x); carries.append(t)
    Cm=sum(t-1 for t in carries)
    assert Cm<=M and carries[-2:]==[1,1] and xs[-2]<xs[-1]
    Gtrial=1/root-1+sum(1/a-1 for a in periods)-Cm
    identity=1/root-1-s/periods[0]+xs[-1]/periods[-1]+sum(
        x*(1/a-1/b) for x,a,b in zip(xs,periods,periods[1:]))
    Gtrue=1/root-1+sum(1/a-1 for a in truth)-Cm
    assert Gtrial==identity and Gtrue>=int(early)+xs[-1]+F(9,10)*Dlt
    q=len(slow); Rs=sum((1/a for a in slow),F(0)); k=0; v=None
    slow_events=[]
    if q:
        # Pick a multiplier avoiding integral sigma, including when k changes.
        mult=1+kappa/4
        if (mult*Rs).denominator==1: mult=1+kappa/3
        sigma=mult*Rs; k=floor(sigma); v=1-(sigma-k)
        assert 0<v<1 and 1+kappa/4<=mult<=1+kappa/2
        phase=mult/slow[0]*v
        for i,a in enumerate(slow):
            rate=mult/a; phase=(phase+rate)%1
            for j in range(int(phase==0),int(phase==0)+3):
                date=min(F(3),(j+phase)/rate)
                slow_events.append((date,('slow',i)))
        slow_phases=sorted({d%1 for d,l in slow_events if 0<d%1<1}|{v})
        points += [(z,('slowcut',z)) for z in slow_phases]
    phases=pack(points,step,Q)
    X=phases[(len(periods)-1,0)]; P=phases[(len(periods)-2,0)]
    assert P<X
    V=phases[('slowcut',v)] if q else None
    omitted={(1,(len(periods)-1,0)),(2,(len(periods)-2,0)),(2,(len(periods)-1,0))}
    assert not omitted.intersection(cells)
    rows=[defaultdict(list) for _ in range(3)]
    rows[0][F(0)] += ['root']*(3 if early else 1)
    if not early:
        rows[0][phases['seed']].append('root'); rows[1][F(0)].append('root')
    rows[1][phases['seed']].append(cells.pop((1,'seed'),None))
    rows[2][phases['seed']].append(cells.pop((2,'seed'),None))
    rows[1][phases['seed'] if early else F(1)].append(cells.pop((1,'seed2'),None))
    for key in columns:
        for r in range(3):
            if (r,key) not in omitted:
                rows[r][phases[key]].append(cells.pop((r,key),None))
    assert not cells
    for date,label in sorted(slow_events):
        r=min(2,floor(date)); x=date-r
        z=phases[('slowcut',x)] if 0<x<1 else x
        rows[r][z].append(label)
    cuts=[F(0),*sorted(phases.values()),F(1)]
    J=10*(n+M+C+10); K=M+3*C+10; eta=Dlt/10; lam=e/(1000*Q)
    D=Cm-q; ell=D+k+1+int(early)
    def charge(t): return D+k+1-int(t>=X)+(int(t>=V) if q else 0)
    g=[charge((a+b)/2) for a,b in zip(cuts,cuts[1:])]
    assert max(g)-min(g)<=1 and max(map(abs,g+[ell]))<=K and g[-1]<=ell
    Phead=sum(1/a-1 for a in head)
    assert Phead==D+Gtrue+Rs
    mean=sum((b-a)*gg for a,b,gg in zip(cuts,cuts[1:],g))
    assert Phead>mean+F(8,10)*Dlt and Phead>ell-1+F(8,10)*Dlt
    assert max(len(g),sum(len(w) for row in rows for w in row.values()),n+2)<=J
    assert all(b-a>=lam/(J+1) for a,b in zip(cuts,cuts[1:]))
    return rows,cuts,g,ell,truth,slow,root,J,K,eta,lam,early,Cm,k,Rs


def verify(head,C,delta, result):
    rows,cuts,g,ell,truth,slow,root,J,K,eta,lam,early,Cm,k,Rs=result
    # Independent symbolic physical dates: all free intervals share rank counts.
    # Use integers large enough for the lemma, without allocating N entries.
    Fn=10**9*(K+1)**4/(eta*eta*lam)
    N=ceil(max(Fn*(J+1)**3,2*Fn*(J+1)*(C+2),100*C*(len(head)+1)/(F(1,50)**2*delta**2)))
    Mfree=N-len(head)-2
    deadlines={'root':root,**{('fast',i):a for i,a in enumerate(truth)},**{('slow',i):a for i,a in enumerate(slow)}}
    borrowed={('fast',len(truth)-2),('fast',len(truth)-1)}
    dates=defaultdict(list); ref=defaultdict(list); first=[[] for _ in range(3)]; offset=0
    for r,row in enumerate(rows):
        for j,z in enumerate(cuts):
            rank=floor(Mfree*z)
            for label in row.get(z,()):
                offset+=1
                if label is not None:
                    day=r*Mfree+rank+offset
                    dates[label].append(day); ref[label].append(r+z)
                    assert abs(day-N*(r+z))<=6*J+4
            if j<len(g):
                assert floor(Mfree*cuts[j+1])>rank
                first[r].append(r*Mfree+rank+offset+1)
    assert set(dates)==set(deadlines)
    for label,a in deadlines.items():
        assert len(dates[label])==3
        bound=N+ell if label in borrowed else ceil(N*a)
        for old,new,x,y in zip([0]+dates[label],dates[label],[F(0)]+ref[label],ref[label]):
            assert new>old and new-old<=bound
            assert y-x<=a-lam/(J+1)
    for j,gg in enumerate(g):
        assert first[1][j]-first[0][j]<=N+gg
        assert first[2][j]-first[1][j]<=N+gg
    last=first[0][-1]+Mfree-floor(Mfree*cuts[-2])-1
    assert last<=N+ell
    return ('early' if early else 'split',bool(slow),k>floor(Rs),Cm)


def main():
    counts=Counter(); delta=F(1,10**8)
    for C,root,extra,slow in [
        (1,F(3,4),[],[]),(1,F(1,2),[],[]),(2,F(1,3),[F(2,5)],[]),
        (2,F(2,3),[F(2,3)]*3,[]),(3,F(2,3),[F(2,3)]*3,[F(3,2),F(2)]),
        (4,F(2,5),[F(3,5)],[F(3,2),F(3,2),F(3,2)]),
        (3,F(3,4),[],[F(2),F(2)]),(3,F(1,2),[],[F(2),F(2)]),
        (4,F(1,50),[F(1,20),F(1,5)],[F(2)]),
    ]:
        M=ceil(2*(C+3)/F(1,50)); tail=[1-i*delta for i in range(1,M+3)]
        # Add a slow ratio just below an integer total-rate crossing after tightening.
        kap=delta**2/(1000*(C+1))
        if slow==[F(2),F(2)]: slow=[F(2), F(2)+kap/4]
        head=[root,*extra,*tail,*slow]
        for additions in ([],[F(1),F(1)+kap/2]):
            h=head+additions
            mode=verify(h,C,delta,build(h,C,delta)); counts[mode]+=1
    # Adversarial packing: ties, clusters near both endpoints, and a long run.
    pts=[(F(1,10**7),'a'),(F(1,10**7),'b'),(1-F(1,10**7),'c'),(1-F(1,10**7),'d')]
    pack(pts,F(1,100),4)
    print(sum(counts.values()),'exact compressed phase-word checks:',dict(counts))

if __name__=='__main__': main()
