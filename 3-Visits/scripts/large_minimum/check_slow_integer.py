"""Exact rational unit-window and slot regressions for slow_integer_radius.md."""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations_with_replacement


def checks(rates, counts):
    w=sorted(rates,reverse=True)
    n=len(w)
    K=round(sum(w))
    z=Q(1,10**6*(2*n+1))
    assert abs(sum(w)-K)<=z**70
    d=z**20
    u=z**22
    tau=z**52
    if w[0]<=Q(1,2)+z**23:
        if w[-1]>=Q(1,2)-d:
            assert n%2==0 and all(abs(1/v-2)<5*d for v in w)
            counts['twice']+=1
        else:
            verify(w,'low',[0,n-1],[(1+u,3,3),(2+z**21,3,3)],0,(0,u),counts)
    if w[0]>1-d:
        return
    b=1
    while b<n and w[b-1]-w[b]<=z**28:
        b+=1
    if all(abs(j*w[0]-round(j*w[0]))>z**24 for j in range(2,b+1)):
        verify(w,'translated' if b>1 else 'unique',[0],[(1+u,2+u,3)],b-1,(0,tau/4),counts)
    if w[0]+w[1]>=1+d and (w[0]-w[2]>=d or w[-1]>=Q(1,2)+d):
        verify(w,'two',[0,1],[(1+u,2+2*u,3),(1+3*u,2+4*u,3)],0,(u,2*u),counts)


def verify(w,case,remove,guard,shift,interval,counts,scale=None,groups=()):
    n=len(w)
    z=Q(1,10**6*(2*n+1))
    z=scale or z
    K=round(sum(w))
    remaining=[v for i,v in enumerate(w) if i not in remove]
    p=[v*(1+z**65) for v in remaining]
    mass=sum(p)
    k=int(mass)
    assert k==K-1-(case=='two')
    for j in range(1,len(p)+2):
        origin=1-(mass-k)-(1+Q(j,len(p)+2))*z**62
        phases=[]
        x=origin
        for v in p:
            x=(x+v)%1
            phases.append(x)
        if all(phases):
            break
    assert 0<origin<1 and all(phases)
    times=list(guard)
    for i,(a,v) in enumerate(zip(phases,p)):
        delay=z**52 if i<shift else 0
        times.append(tuple(min(Q(3),(a+j)/v+delay) for j in range(3)))
    events=[]
    for rate,trip in zip([w[i] for i in remove]+remaining,times):
        for a,b in zip((0,)+trip,trip):
            assert 0<=b-a<1/rate-z**66
        events.extend(trip)
    assert sum(t<=1 for t in events)<=k
    left,right=interval
    events.extend(restore(groups,z,left))
    K+=sum(h for h,m in groups)
    assert sum(t<=1 for t in events)<=K-1-(case=="two")
    lo=(3*left+right)/4
    hi=(left+3*right)/4
    cuts=sorted({Q(0),Q(1),lo,hi,*(t%1 for t in events)})
    idx=cuts.index(lo),cuts.index(hi)
    new=[0]+[(1-(len(cuts)-1)*z**70)*x+i*z**70 for i,x in enumerate(cuts[1:-1],1)]+[1]
    mapping=dict(zip(cuts,new))
    assert new[idx[1]]-new[idx[0]]>z**54
    moved=[int(t)+mapping[t%1] for t in events]
    for i,(a,b) in enumerate(zip(new,new[1:])):
        t=(a+b)/2
        gap1=sum(t<v<t+1 for v in moved)-(case=='two')
        gap2=sum(t+1<v<t+2 for v in moved)-1
        assert max(gap1,gap2)<=K-(idx[0]<=i<idx[1]),(case,w,i)
    replay([w[i] for i in remove]+remaining, groups, moved, new, idx,
           K, case == 'two', z)
    counts[case]+=1


def replay(w, groups, events, cuts, bounds, k, retired, z, physical_size=None):
    """Reconstruct integer slots, compressing each run of ordinary ranks."""
    # Use the upper threshold from Section 4, not a sampled row length.
    N = physical_size or z.denominator**235
    rates = list(w)
    for h, m in groups:
        rates.extend([Q(h, m)]*m)
    M = N-len(rates)
    free = M-1
    assert len(events) == 3*len(rates)
    fixed = sorted((t, i//3) for i, t in enumerate(events))
    day = 3 if retired else 2
    starts = []
    visits = [[] for _ in rates]
    pos = 0
    for row in range(3):
        if row == 1 and not retired:
            day += 1
            assert day-2 <= M+k
        starts.append([])
        for x, y in zip(cuts, cuts[1:]):
            while pos < len(fixed) and fixed[pos][0] <= row+x:
                day += 1
                visits[fixed[pos][1]].append(day)
                pos += 1
            length = int(y*free)-int(x*free)
            assert length > 0
            starts[row].append(day+1)
            day += length
        if row == 0:
            assert day <= M+k
    for _, label in fixed[pos:]:
        day += 1
        visits[label].append(day)
    assert day == 3*N
    for rate, dates in zip(rates, visits):
        assert len(dates) == 3
        assert all(0 < b-a <= N//rate for a, b in zip([0]+dates, dates))
    for j, (a, b, c) in enumerate(zip(*starts)):
        assert max(b-a, c-b) <= M+k-(bounds[0] <= j < bounds[1])


def rational_case(w,counts):
    n=len(w)
    z=Q(1,10**6*(2*n+max(v.denominator for v in w)+1))
    groups=[]
    rem=[]
    for v,cnt in Counter(w).items():
        h,m=v.numerator,v.denominator
        groups.extend([(h,m)]*(cnt//m))
        rem.extend([v]*(cnt%m))
    if max(w)<=Q(1,2):
        return
    if not rem:
        h,m=max(groups,key=lambda pair:Q(*pair))
        groups.remove((h,m))
        rem=[Q(h,m)]*m
        assert h*2>m
        mode='two'
    else:
        mode='unique' if rem.count(max(rem))==1 else 'translated'
    assert len(rem)>=2
    # Replay the base and all restored slots on the same phase partition.
    a=sorted(rem,reverse=True)
    u=z**22
    if mode=='two':
        verify(a,mode,[0,1],[(1+u,2+2*u,3),(1+3*u,2+4*u,3)],0,(u,2*u),counts,z,groups)
    else:
        verify(a,mode,[0],[(1+u,2+u,3)],a.count(max(a))-1,(0,z**52/4),counts,z,groups)


def restore(groups,z,left,offset=None,step_size=None):
    for i,(h,m) in enumerate(groups,1):
        b=left+(offset if offset is not None else i*z**55)
        e=step_size or z**59
        slots=[[] for _ in range(m)]
        for row in range(3):
            for j in range(h):
                step=0
                if m<2*h:
                    step=(j*pow(m-h,-1,h))%h
                    if row==2 and j==0:
                        step=h
                elif m==2*h and row==2:
                    step=1
                elif 2*h<m<3*h:
                    step=j
                slots[(row*h+j)%m].append(row+b+Q(j,h)-step*e)
        for triple in slots:
            triple.extend([3]*(3-len(triple)))
            assert len(triple)==3
            assert all(0<=r-l<Q(m,h)-z**66 for l,r in zip([0]+triple,triple))
            yield from triple


if __name__=='__main__':
    counts=Counter()
    profiles=0
    extra=Counter()
    missed=0
    for denom in (5,8,11):
        for n in range(2,7):
            for a in combinations_with_replacement(range(1,denom),n):
                if sum(a)%denom==0:
                    w=[Q(x,denom) for x in a]
                    old=sum(counts.values())
                    checks(w,counts)
                    if old==sum(counts.values()):
                        missed+=1
                        before=sum(extra.values())
                        rational_case(w,extra)
                        assert sum(extra.values())>before
                    profiles+=1
    for sign in (-1,0,1):
        tiny=sign*Q(1,10**600)
        for a in ((70,70,35,25),(60,60,60,60,60),(50,40,10),(55,55,55,35),(90,60,30,20)):
            w=[Q(x,100) for x in a]
            w[0]+=tiny
            checks(w,counts)
        checks([Q(7,10)+Q(1,10**260),Q(7,10),Q(3,5)-Q(1,10**260)+tiny],counts)
    print(profiles,'integer-mass grid profiles, all covered after restoration')
    print('Branch checks incl. boundary examples:',dict(counts))
    print('Additional profiles covered by primitive groups:',missed)
    for m in range(2,14):
        for h in range(1,m):
            rational_case([Q(3,4)]*4+[Q(h,m)]*m+[Q(1,2)]*2,extra)
            rational_case([Q(7,10),Q(7,10),Q(3,5)]+[Q(h,m)]*m,extra)
    print('Base + primitive replays:',dict(extra))
