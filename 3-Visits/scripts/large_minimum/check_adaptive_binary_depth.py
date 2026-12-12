"""Exact regression for the anchored packing and adaptive sparse-depth bound.

The full-word fixtures use the original cutoff's mesh and witnesses. Separate
amortization fixtures use deliberately enlarged a so failure intervals can be
observed at small depths. Neither run performs QE or physical calendar lifting.
"""
from fractions import Fraction as F
from math import ceil, floor
from random import Random
from check_binary_phase_certificate import Word, anchored_spread, build, main


def packing_cases():
    rng = Random(4126)
    tested = 0
    for size in (1, 5, 20, 100, 250):
        for q in (0, 1, 3, 6):
            for limited in (False, True):
                w = Word()
                # Ties, endpoint anchors, and movable points in anchor collars.
                fixed = [F(1,10**9), F(1,2), F(9,10), F(3,4), F(1,4), F(1,3)][:q]
                anchors = {w.point('Y',z) for z in fixed}
                u = size + q + 1
                s = F(1,1000)
                if q and not limited:
                    # The first anchor is tiny but there are no nearby movable
                    # points; the proof only needs d<=its endpoint distance.
                    s = min(s,u*min(fixed)/2)
                d = min(s/u,F(1,10**10)) if limited else s/u
                pool = [F(1,10),F(1,4),F(1,3),F(1,2),F(3,4),F(9,10)]
                ids = [w.point('X',rng.choice(pool)) for _ in range(size)]
                old = w.phases[:]
                order = sorted(ids,key=lambda i:(old[i],i))
                # Treat consecutive pairs as disjoint intervals (possibly
                # sharing coordinates before separation).
                pairs = list(zip(order[::2],order[1::2]))
                anchored_spread(w,anchors,d,s,u)
                increase = sum(w.phases[b]-w.phases[a]-old[b]+old[a] for a,b in pairs)
                assert 0<=increase<=2*s
                tested+=1
    # Several collars that overlap when the separation requirement is too
    # weak are excluded by the proof's rho/2 condition; check a legal tight
    # pair with touching collars, and an exact point on a collar boundary.
    w=Word(); d=F(1,1000); fixed={w.point('Y',F(1,2)),w.point('Y',F(1,2)+2*d)}
    w.point('X',F(1,2)-d); w.point('X',F(1,2)); w.point('X',F(1,2)+d)
    anchored_spread(w,fixed,d,F(1,100),10)
    print('Anchored packing cases:',tested+1)


def cap(beta_gain):
    return min(F(1,100),beta_gain/4)


def check_dyadic_edges(stats, tags, starts, a, tau, C):
    changes=0; saturated=0; longest=0; run=0
    for i in range(1,len(starts)):
        p,n=starts[i-1:i+1]; prev,cur=stats[i-1:i+1]
        G0,G1=prev['gain'],cur['gain']; beta=cap(G1)
        mass=sum(abs(q-t) for t,q in tags[p:n]); x=n*abs(tags[n][1]-tags[n][0])
        assert G0>tau/2 and G1>tau/2
        assert mass>=x/2
        changed=prev['rounded']!=cur['rounded'] or prev['roots']!=cur['roots']
        if changed:
            changes+=1; run=0
        else:
            assert G1-G0>=mass/2
            if x>=a*beta and beta<F(1,100):
                assert G1>=(1+a/16)*G0
                run+=1; longest=max(longest,run)
            else: run=0
        if x>=a*beta and beta==F(1,100):
            assert mass>=a/200; saturated+=1
    assert changes<=32*(C+1)
    assert saturated<=floor(200*C/a)
    return changes,saturated,longest


def dyadic_cases():
    C=2; delta=F(1,10000); tau=delta**2/100; a=F(1,4)
    cases=[]
    # M-rich, A/M mixed, and bounded rounded slow labels interspersed with
    # canonical tails. The head starts at a deliberately small test index,
    # but every new unrounded label is in its native band.
    for mixed in (False,True):
        for slow in (False,True):
            tags=[(2,F(19,10))]
            for i in range(1,65):
                b=F(1,8*i)
                t=1 if mixed and i%3 else 2
                if slow and i in (9,19): tags.append((1,1+b))
                else: tags.append((t,t-b))
            cases.append((tags,'M'))
    aw=[(1,1-F(2*i,10000)) for i in range(1,31)]
    for mixed in (False,True):
        tags=aw+[(2 if mixed and i%2 else 1,(2 if mixed and i%2 else 1)-F(1,1000*i)) for i in range(1,66)]
        cases.append((tags,'A'))
    edges=0; summary=[0,0,0]
    for tags,rich in cases:
        tags=sorted(tags,key=lambda x:abs(x[1]-x[0]),reverse=True)
        starts=[8,16,32,64] if rich=='M' else [40,80]
        stats=[]
        for n in starts:
            data={}; build(tags[:n],C,delta,rich,anchored=True,stats=data); stats.append(data)
        vals=check_dyadic_edges(stats,tags,starts,a,tau,C)
        summary=[x+y for x,y in zip(summary,vals)]; edges+=len(starts)-1
    # Synthetic fixed-charge failure run: each succeeding block adds the
    # minimum gain implied by the sparse width predicate. It must reach the
    # beta cap on the logarithmic bound, not after O(1/tau) steps.
    G=tau/2; a=F(1,4); k=0
    while cap(G)<F(1,100):
        G*=1+a/16; k+=1
    L=1
    while 2**L*tau<1: L+=1
    assert k<=ceil(16/a)*(L+1)
    print('Dyadic full-word edges:',edges,'(changed, saturated failures, growing run sum):',summary)
    print('Synthetic proportional-growth steps to cap:',k)


if __name__=='__main__':
    main(anchored=True)
    packing_cases()
    dyadic_cases()
