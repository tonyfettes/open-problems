#!/usr/bin/env python3
"""Single displacements with strictly interleaved reservations."""
from collections import Counter
from fractions import Fraction as Q
from random import Random

from check_hall_chains import dates, deficiency, verify, windows
from check_mixed_exchange import peel
from check_mixed_middle_row import (base, common_intervals, interval_match,
                                    lift_large, middle_intervals, schedule)


def compressed(D,r,ds):
    # The upstream base() additionally asserts a bound for peeled inputs.
    # Apply the same rank rematching directly on unreduced profiles.
    M=D-r
    raw=schedule([D]*M+[v-D for v in ds[r:]])
    w=[v if v<M else v+r for v in raw]
    pairs=dates(w,M+len(ds))
    a=sorted(u for u,v in pairs[:M])
    c=sorted(v for u,v in pairs[:M])
    for i,(u,v) in enumerate(zip(a,c)):
        assert u<=D and 1<=v-u<=D
        w[u-1]=w[v-1]=i
    if ds[-1]<=3*(M+len(ds))-3:
        assert (w,a,c)==base(D,r,ds)
    return w,a,c


def model(D,r,ds):
    k,M = len(ds),D-r
    assert D>=7*r and r>=3 and 2*r<k and 2*k<9*r
    assert tuple(sorted(ds))==ds and ds[0]>D and ds[r]>=2*D
    assert sum(Q(D,d) for d in ds)<=r
    b=k-r
    while b and ds[r+b-1]>=3*D-2*r+2*b-1:
        b-=1
    assert 2<=b<r
    data=compressed(D,r,ds)
    w,a,c=data
    pairs=dates(w,M+k)
    outer=range(D,D+b)
    if min(pairs[i][0] for i in outer)>=a[-1]:
        return None
    p=sum(pairs[i][0]<=D for i in outer)
    g=r-p
    assert g>=2 and a[:g]==list(range(1,g+1))
    assert c[:g]==list(range(g+1,2*g+1)) and c[g]>D
    assert sorted(a[g:]+[pairs[i][0] for i in outer if pairs[i][0]<=D])==list(range(2*g+1,D+1))
    assert all(pairs[i][1]>D for i in outer)
    S=w[D]
    assert S in outer and pairs[S][0]==D+1
    P=min((i for i in outer if ds[i-M]>2*D),key=lambda i:pairs[i][1])
    R=min(outer,key=lambda i:pairs[i][1])
    if R!=P:
        assert ds[R-M]==2*D and pairs[P][1]-D<=pairs[R][0]
    return data,pairs,g,S,P,R


def repair(D,r,ds,info,C,row,h,early,stats):
    data,pairs,g,S,P,R=info
    k,M=len(ds),D-r
    H=3*D+2*(k-2*r)
    w=lift_large(D,r,ds,data,{i:j for j,i in enumerate(row,1)},list(range(r)),C)
    hole=H+k+1 if early else H+1
    q=2*D+h
    assert g<=w[q-1]<M and w[hole-1]==M
    w[q-1]=M
    w[hole-1]=-1
    d=(D,)*M+ds
    z=dates(w,M+k)
    assert all(0<v-u<=dd for dd,ts in zip(d,z) for u,v in zip([0]+ts,ts))
    a=[ts[1] for ts in z]
    assert deficiency(d,a)==1
    history=[]
    scores=[1]

    def step(old,new):
        assert new not in a
        a[a.index(old)]=new
        history.append((old,new))
        scores.append(deficiency(d,a))
        assert scores[-1]<=scores[-2]
        if new==last_move:
            assert scores[-1]==0

    last_move=min(hole,z[P][2]) if P==R else z[P][1]
    B=z[R][1]
    x=sorted(ts[1]-D for ts in z[g:M])
    Z=[v-D for v in data[2][g:]]
    assert all(v>=u for u,v in zip(Z,x))
    first=[ts[0] for ts in z[g:M]]
    target=sorted([v for v in Z if v!=h]+[B-2*D])
    U=None
    special=False
    if C<2*g:
        stats['early cut']+=1
    else:
        first=data[1][g:].copy()
        holes=sorted(i for i in range(C+1,D+1) if data[0][i-1]>=D)
        low=[i for i in range(g) if z[i][2]<=D]
        low_mid=sorted((i for i in range(M,D) if z[i][0]<=D),key=lambda i:z[i][0])
        assert len(low)+len(low_mid)==len(holes)
        for i,t in zip(low+low_mid,holes):
            if i>=M:
                assert z[i][0]<=t
            z[i][2 if i<g else 0]=t
        if not low:
            stats['positive early thirds']+=1
            j=max(range(g),key=lambda i:z[i][2])
            v=z[j][2]-D
            eligible=[s for s in x if h<=s<v]
            if eligible:
                s=min(eligible)
                x[x.index(s)]=v
                x.sort()
                z[j][2]=D+s
                step(D+s,D+v)
        else:
            stats['spare positions']+=1
            special=len(low)==g and pairs[P][0]<=C
            if special or any(s<v for s,v in zip(x,target)):
                # Choose an anchor in the inserted row. Move its first visit
                # to the first spare, and give the old first to an early third.
                j=next(j for j,s in enumerate(x) if (special or s>=h) and s<=C)
                s=x[j]
                u=holes[0]
                U=data[0][u-1]
                assert first[j]<=C and pairs[U][0]==u
                z[low[0]][2]=first[j]
                first[j]=u
                first.sort()
                x[j]=u
                x.sort()
                z[U][0]=D+s
                step(D+s,D+u)
    if pairs[P][0]<=C:
        stats['unshifted donor']+=1
        if special:
            stats['two spare transfers']+=1
            z[S][0]=z[U][0]
            z[U][0]=z[low[1]][2]
            z[low[1]][2]=z[P][0]
        else:
            j=next(i for i in range(g) if z[i][2]>D)
            z[S][0]=z[j][2]
            z[j][2]=z[P][0]
        z[P][0]=2*D+1
    elif pairs[P][0]<=D:
        stats['shifted donor']+=1
        z[P][0],z[S][0]=z[S][0],z[P][0]
    else:
        stats['later donor']+=1
    old=z[P][1]
    z[P]=[z[P][0],min(hole,z[P][2]),max(hole,z[P][2])]
    step(old,z[P][1])
    if R!=P:
        stats['bridge']+=1
        z[R][1]=old
        step(B,old)
    for j,(f,v,t) in enumerate(zip(first,x,target),g):
        z[j]=[f,D+v,2*D+t]
    assert sorted(a)==sorted(ts[1] for ts in z)
    verify(D,r,ds,z)
    assert len(history)<=2+(P!=R)
    stats[scores.index(0)]+=1
    stats["full length "+str(len(history))]+=1
    if scores[-2]==0:stats["early finish"]+=1
    return history


def sharp(r,stats):
    D=7*r
    M,H,g=6*r,3*D+2,r-3
    ds=((D+5,)+tuple(range(2*D-r+2,2*D+1))+(2*D,)*2+
        (2*D+7,)*8+(3*D-r-1,)*(r-11)+(3*D+10,)*2)
    info=model(D,r,ds)
    data,pairs,gg,S,P,R=info
    assert g==gg and peel(D,r,ds)[0]==ds
    assert pairs[D:D+3]==[[D-1,13*r],[D,13*r+1],[D-7,13*r+2]]
    assert data[2][g:]==list(range(D+8,D+5*r+11))
    y=[v for v in range(1,r) if v not in (3,8)]
    x=[8]+list(range(r,6*r+2))
    u=[3]+list(range(6*r+2,D+1))
    cols=y+x+u
    row=sorted(range(D),key=cols.__getitem__)
    assert repair(D,r,ds,info,D,row,8,True,stats)==[
        (D+8,D+r-1),(20*r+2,H+r+3),(20*r,20*r+2)]
    w=lift_large(D,r,ds,data,dict(enumerate(y+x+u)),list(range(r)),D)
    w[2*D+7]=M
    w[H+len(ds)]=-1
    a=[ts[1] for ts in dates(w,M+len(ds))]
    jobs=list(windows((D,)*M+ds,a))
    for t in [2*D+8,3*D-r+1,H]:
        assert sum(v<=t for _,v in jobs)==t+1
    assert sum(D+r<=v and t<=2*D for v,t in jobs)==D-r+1


def no_ties(r,stats):
    D=7*r
    M,H,g=6*r,3*D+2,r-1
    ds=(3*D//2+1,)+(2*D+1,)*(r+1)+(H,)*(r-1)
    info=model(D,r,ds)
    data,pairs,gg,S,P,R=info
    assert g==gg and P==R and peel(D,r,ds)[0]==ds
    assert pairs[D][0]==D-6
    y=[1]+list(range(3,r+1))
    x=[2]+list(range(2*r,D))
    u=list(range(r+1,2*r))+[D]
    cols=y+x+u
    row=sorted(range(D),key=cols.__getitem__)
    assert len(repair(D,r,ds,info,D,row,2,True,stats))==2
    w=lift_large(D,r,ds,data,dict(enumerate(cols)),list(range(r)),D)
    w[2*D+1]=M
    w[H+len(ds)]=-1
    a=[ts[1] for ts in dates(w,M+len(ds))]
    jobs=list(windows((D,)*M+ds,a))
    for t in [2*D+2,H]:
        assert sum(v<=t for _,v in jobs)==t+1


def exercise(D,r,ds,info,C,h,early,rng,stats):
    (w,a,c),g=info[0],info[2]
    M,k=D-r,len(ds)
    H=3*D+2*(k-2*r)
    keep=H+1 if early else H+k+1
    if keep>2*D+h+ds[0]:
        return False
    req=common_intervals(D,a,c,C)
    req+=[(max(1,2*D+h-ds[0]-C),min(D,ds[0]-C),M)]
    req+=middle_intervals(D,r,ds,H-3*D,list(range(r)),C)[1:]
    cols=interval_match(req,D)
    if not cols:
        return False
    row=sorted(cols,key=cols.get)
    bounds={i:(l,v) for l,v,i in req}
    for _ in range(2*D):
        i,j=rng.sample(range(D),2)
        l,v=bounds[row[i]]
        ll,vv=bounds[row[j]]
        if l<=j+1<=v and ll<=i+1<=vv:
            row[i],row[j]=row[j],row[i]
    repair(D,r,ds,info,C,row,h,early,stats)
    return True


def sweep():
    stats=Counter()
    rng=Random(4749)
    for r in range(4,10):
        D=7*r
        for b in range(2,r):
            ds=(2*D,)*r+(2*D+1,)*b+(3*D+3,)*(r+1-b)
            # Deleted ranks may require a higher deadline.
            ds=ds[:r+b]+tuple(max(3*D+3,3*D-2*r+2*i-1) for i in range(b+1,r+2))
            if sum(Q(D,v) for v in ds)>r:
                continue
            info=model(D,r,ds)
            if not info:
                continue
            stats['profiles']+=1
            Z=[v-D for v in info[0][2][info[2]:]]
            for C in range(D+1):
                for early,h in [(True,Z[0]),(False,Z[-1])]:
                    if not exercise(D,r,ds,info,C,h,early,rng,stats):
                        stats['no start']+=1
    print('cut sweep',dict(stats))


def random_check():
    rng=Random(4037)
    stats=Counter()
    for _ in range(3000):
        r=rng.randint(4,22)
        D=rng.randint(7*r,10*r)
        b=rng.randint(2,r-1)
        z=rng.randint(0,b-2)
        m=rng.randint(1,(5*r-1)//2)
        u=rng.randint(1,b-z-1)
        group=[0]*z+[u]*(b-z)
        if rng.randrange(2):
            group=sorted(rng.randint(0,b-1) for _ in range(b))
        ds=tuple(sorted(rng.randint(2*D-r,2*D) for _ in range(r)))
        ds+=tuple(2*D+i for i in group)+(100*D,)*(r+m-b)
        if sum(Q(D,v) for v in ds)>r:
            continue
        info=model(D,r,ds)
        if not info:
            continue
        stats['profiles']+=1
        Z=[v-D for v in info[0][2][info[2]:]]
        for C in [D,rng.randrange(D+1),info[1][info[4]][0]]:
            if C>D:continue
            if not exercise(D,r,ds,info,C,rng.choice(Z),rng.choice([True,False]),rng,stats):
                stats['no start']+=1
    print('random',dict(stats))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    stats=Counter()
    for r in range(24,124):
        sharp(r,stats)
    print('sharp',dict(stats))
    stats=Counter()
    for r in range(6,106):
        no_ties(r,stats)
    print("no ties",dict(stats))
    sweep()
    random_check()
