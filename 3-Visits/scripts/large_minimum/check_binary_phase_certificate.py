"""Exact-rational regression for the separated-witness branch of
explicit_binary_cutoff.md (blob 377b4503253e534178e63eba281bff79a0c39c86).

Build an actual typed word; independently check the three coverage predicates.
Not QE, not a physical integer-calendar checker, not an exhaustive profile cover.
The slow-word search is only a fixture generator, not the proposed cutoff algorithm.
Run: python3 -B check_binary_phase_certificate.py
"""
from fractions import Fraction as F
from dataclasses import dataclass, field
from collections import Counter
from copy import deepcopy
from random import Random
from math import ceil

@dataclass
class Word:
    # One ID = one marked phase. X has cells in rows 0 and 2; Y in row 1;
    # I is a cut carrying an extra row-2 visit. Tail dates have no phase ID.
    phases: list = field(default_factory=list)
    kinds: list = field(default_factory=list)
    visits: dict = field(default_factory=dict)
    cancels: set = field(default_factory=set)
    ties: list = field(default_factory=list)  # required ordering of coincident IDs
    def point(self, kind, z):
        self.phases.append(F(z)); self.kinds.append(kind)
        return len(self.phases)-1
    def dates(self, label, *v):
        assert label not in self.visits
        self.visits[label] = list(v)
    def date(self, cell):
        row, point = cell
        return F(3) if row == 3 else row + self.phases[point]
    def J(self):
        return sum(k != 'I' for k in self.kinds)
    def spread(self, s, u):
        # Topological tie order; check the tie requirements, even though IDs
        # are deliberately created in construction order rather than phase order.
        remaining = set(range(len(self.phases))); order = []
        while remaining:
            z = min(self.phases[i] for i in remaining)
            group = {i for i in remaining if self.phases[i] == z}
            while group:
                eligible = [i for i in group if not any(b == i and a in group for a,b in self.ties)]
                assert eligible, 'cycle in tie order'
                i = min(eligible); order.append(i); group.remove(i); remaining.remove(i)
        for a,b in self.ties:
            assert order.index(a) < order.index(b)
        for j,i in enumerate(order, 1): self.phases[i] += s*j/u

def anchored_spread(w, anchors, d, s, u):
    """Keep fixed phases; expand movable gaps by d, skipping anchor collars."""
    fixed=sorted(w.phases[i] for i in anchors)
    assert all(b-a>=d for a,b in zip([F(0)]+fixed,fixed+[F(1)]))
    remaining=set(range(len(w.phases)))-anchors; order=[]
    while remaining:
        z=min(w.phases[i] for i in remaining)
        group={i for i in remaining if w.phases[i]==z}
        while group:
            eligible=[i for i in group if not any(b==i and a in group for a,b in w.ties)]
            assert eligible
            i=min(eligible); order.append(i); group.remove(i); remaining.remove(i)
    shift=F(0); old=w.phases[:]
    for j,i in enumerate(order,1):
        z=old[i]+j*d+shift
        for a in fixed:
            if a-d<z<a+d:
                shift+=a+d-z; z=a+d
        w.phases[i]=z
    assert len(order)+len(anchors)<=u
    assert all(w.phases[i]==old[i] for i in anchors)
    assert all(0<=w.phases[i]-old[i]<=2*s for i in order)
    assert all(w.phases[b]-w.phases[a]>=old[b]-old[a]+d for a,b in zip(order,order[1:]))
    z=[F(0)]+sorted(w.phases)+[F(1)]
    assert all(b-a>=d for a,b in zip(z,z[1:]))
    assert all(w.phases[a]<w.phases[b] for a,b in w.ties)

TAIL = (3,None)

def wait_slacks(w, ratios):
    for i,vs in w.visits.items():
        ts = [F(0)] + [w.date(v) for v in vs]
        for a,b in zip(ts,ts[1:]):
            yield ratios[i] - (b-a)

def delay_length(w):
    # Independent scan of physical events. Cancel only the unused third cell
    # of an actual X; an idle unused X does not cancel anything.
    events = [(w.phases[i],1) for i,k in enumerate(w.kinds) if k=='I']
    events += [(w.phases[i],-1) for i in w.cancels]
    delay=0; last=F(0); length=F(0)
    for z,change in sorted(events):
        assert 0 <= delay <= 1, 'illegal delay prefix'
        length += delay*(z-last)
        delay += change; last=z
        assert 0 <= delay <= 1, 'illegal delay event'
    return length+delay*(1-last)

def verify_word(w, tagged, lam, eta, C, c, R, tail=F(0), dstar=F(1,10)):
    """Check actual cells and both sparse + populated positive predicates.
    Does not consult the allocation mode or surrogate ratios."""
    n=len(tagged); u=10*(n+1); J=w.J(); D0=100*(C+1); K=100*(D0+C+1)
    ratios=[a for _,a in tagged]; sp=lam/u
    assert n>0 and set(w.visits)==set(range(n))
    assert 0<lam<=F(1,100) and 0<eta<=F(1,100)
    assert sp<=F(1,100*(n+1))
    assert all(c<=a<=R for a in ratios)
    dev=[abs(a-t) for t,a in tagged]
    assert all(b>0 for b in dev) and sum(dev)+tail<=C
    assert sum(a>t for t,a in tagged)<=C
    assert dev==sorted(dev,reverse=True) and 0<=tail<=dev[-1]
    assert J<=3*n and abs(J-sum(F(2,t) for t,_ in tagged))<=D0
    assert len(w.phases)<=u and w.kinds.count('I')<=3*n
    assert len(w.phases)==len(w.kinds)
    assert all(k in ('X','Y','I') for k in w.kinds)
    assert all(0<=i<len(w.kinds) and w.kinds[i]=='X' for i in w.cancels)
    z=[F(0)]+sorted(w.phases)+[F(1)]
    assert all(b-a>2*sp for a,b in zip(z,z[1:])), 'phase margin'
    used=set(); tails=0
    for i,vs in w.visits.items():
        assert len(vs)==3
        last=F(0)
        for row,p in vs:
            if row==3:
                assert p is None; tails+=1
            else:
                assert p is not None and 0<=p<len(w.kinds)
                k=w.kinds[p]
                assert (k=='X' and row in (0,2)) or (k=='Y' and row==1) or (k=='I' and row==2)
                assert (row,p) not in used, 'double-used physical cell'
                assert not (row==2 and p in w.cancels), 'canceled cell used'
                used.add((row,p))
            date=w.date((row,p))
            assert date>=last and (date>last or row==3), 'visit order'
            assert date-last<ratios[i]-2*sp, 'deadline margin'
            last=date
    assert tails<=3*n and tails<=u
    assert all((2,i) in used for i,k in enumerate(w.kinds) if k=='I'), 'empty insertion'
    L=delay_length(w); P0=sum(2/a for a in ratios)-J
    assert P0>2*eta and P0-L>2*eta, 'gain margin'
    P=max(100,K,1/dstar,1/eta,1/lam)
    assert tail<eta*sp/(10**9*(K+1)**2)
    assert tail<eta*sp/(10**12*(K+1)**2)
    assert tail<F(1,100*u*P**30)
    return L


SLOW_MODES=Counter()

def slow_word(a, ids, zeta0):
    """Generate actual slow word using ideal decisions, strict rational
    continuations, and then separate all slow points. Retry is test-only."""
    ids=sorted(ids,key=lambda i:a[i],reverse=True)
    if not ids: return Word(), None, F(0)
    y=F(0); plan=[]
    for i in ids:
        q=a[i]; B=q<=F(3,2); p=2*q-2 if B else q-2
        if y+p<=1: mode='continue'; x=y+p
        elif y+p<=q: mode='close'; x=F(0)
        else: mode='cheap'; x=y+p-q
        plan.append((i,B,p,mode)); y=x
    for k in range(8,1024):
        w=Word(); e=F(1,2**k); y=F(0); xprev=None; terminal=None
        try:
            for j,(i,B,p,mode) in enumerate(plan):
                q=a[i]; start=xprev is None
                if mode=='close':
                    assert y+p>1
                    out=TAIL; x=F(1); xnext=None
                else:
                    x=y+p-e-(q if mode=='cheap' else 0)
                    assert 0<x<1
                    if j==len(plan)-1:
                        xnext=w.point('I',x); terminal=xnext
                    else: xnext=w.point('X',x)
                    out=(2,xnext)
                v=[] if start else [(0,xprev)]
                if B and mode!='cheap':
                    low=max(F(1),2+x-q); high=min(F(2),y+q)
                    assert low<high
                    v.append((1,w.point('Y',(low+high)/2-1)))
                v.append(out)
                while len(v)<3: v.append(TAIL)
                w.dates(i,*v)
                y=F(0) if mode=='close' else x; xprev=xnext
            G=sum(2/a[i] for i in ids)-w.J()
            assert min(wait_slacks(w,a))>0
            if terminal is None: assert G>=0
            else: assert G>1-w.phases[terminal]
            margin=min([F(1,100),*wait_slacks(w,a),*w.phases,*(1-z for z in w.phases)])
            w.spread(margin/10,max(1,len(w.phases)))
            z=[F(0)]+sorted(w.phases)+[F(1)]
            slack=min([*wait_slacks(w,a),*(b-b0 for b0,b in zip(z,z[1:]))])
            assert slack>=zeta0
            if terminal is not None: assert G>=1-w.phases[terminal]+zeta0
            SLOW_MODES.update(mode for _,_,_,mode in plan)
            SLOW_MODES["open" if terminal is not None else "closed"]+=1
            return w,terminal,G
        except AssertionError: continue
    raise AssertionError('could not construct strict slow fixture')


def build(tagged,C,delta,rich,c=F(1,4),R=F(4),anchored=False,stats=None):
    tagged=sorted(tagged,key=lambda ta:abs(ta[1]-ta[0]),reverse=True)
    n=len(tagged); assert n>0
    true=[q for _,q in tagged]; tau=delta**2/100
    l=12*ceil(max(100,4/c,10**5*(C+1)/(tau*c*c))); h=F(1,l)
    a=[]; rounded=[]
    for i,q in enumerate(true):
        if F(2,3)<q<1 or F(7,4)<=q<2: x=q
        else:
            x=(q//h)*h
            if x in (1,2): x-=h
            rounded.append(i)
        assert c/2<=x<=q<=R and q-x<=2*h and x not in (1,2)
        a.append(x)
    assert len(rounded)<=8*C
    assert sum(2/x-2/q for x,q in zip(a,true))<tau/100
    A=sorted([i for i,q in enumerate(a) if F(2,3)<q<1],key=lambda i:a[i])
    M=[i for i,q in enumerate(a) if F(3,2)<q<2]
    B=[i for i,q in enumerate(a) if 1<q<=F(3,2) or 2<q<=3]
    early=[i for i,q in enumerate(a) if q<=F(2,3)]
    late=[i for i,q in enumerate(a) if q>3]
    assert len(A)+len(M)+len(B)+len(early)+len(late)==n
    if rich=='M': assert any(t==2 and F(15,8)<=q<=2-delta for t,q in tagged)
    else:
        # The actual proof uses pairwise-separated witnesses. Select a maximal
        # separated subsequence from eligible true short deficits.
        ws=sorted(1-q for t,q in tagged if t==1 and F(7,8)<=q<=1-delta)
        selected=[]
        for x in ws:
            if not selected or x-selected[-1]>=delta: selected.append(x)
        assert len(selected)>=5*C+20
    gamma={i:2/a[i]-2 for i in A}; ell={i:2*(1-a[i]) for i in A}
    S=sum(gamma.values(),F(0)); b=sum(ell.values(),F(0)); assert S<=4*C
    m0=100*(C+1); Dl=l*(ceil(R*l)+1)**(8*C)
    zeta0=min(F(1,1000),c/100,h/100,F(1,Dl*(4*m0)**m0))
    w,term,G=slow_word(a,B,zeta0)
    t=F(1) if term is None else w.phases[term]
    y0=min(zeta0/100,c/100,tau/(100*(4*C+5))); s=y0/10
    anchors=set(); rho=zeta0/(100*m0)
    if anchored:
        anchors=set(range(len(w.phases)))
        y0=min(c/100,tau/(100*(4*C+5))); s=y0/10
    root_count=0; L0=0; spare=False; disjoint=False
    if rich=='M':
        if not A: mode='M-empty'
        elif (root_count:=int(S+tau))>=1: mode='M-root'; L0=root_count+1
        elif b+tau/2<=t: mode='M-disjoint'; disjoint=True
        else: mode='M-spare'; root_count=1; L0=2; spare=True
    elif S<=1+tau:
        if b+tau/2<=t: mode='A-disjoint'; disjoint=True
        else: mode='A-spare'; root_count=1; L0=2; spare=True
    else: mode='A-root'; root_count=int(S-tau); L0=3*root_count
    for i in early:
        xs=[w.point('X',y0) for _ in range(3)]
        w.ties.extend(zip(xs,xs[1:])); w.dates(i,*[(0,x) for x in xs])
    for i in M:
        z=F(1,2)
        if anchored and i in rounded:
            # At most m0 fixed points. This grid has more than 100*m0
            # choices within the allowed middle neighborhood.
            z=next(z for z in (F(1,2)-zeta0+j*rho for j in range(200*m0+1))
                   if all(abs(z-w.phases[a])>=rho for a in anchors))
        p=w.point('Y',z); w.dates(i,(1,p),TAIL,TAIL)
        if anchored and i in rounded: anchors.add(p)
    for i in late: w.dates(i,TAIL,TAIL,TAIL)
    if disjoint:
        y=y0; prev=None
        for i in A:
            x=y+ell[i]; left=w.point('I',y); right=w.point('X',x)
            mid=w.point('Y',(x+y)/2); w.cancels.add(right)
            if prev is not None: w.ties.append((prev,left))
            w.dates(i,(0,right),(1,mid),(2,left)); prev=right; y=x
    elif root_count:
        assert 1<=root_count<=len(A) and L0+int(spare)<=3*root_count
        starts=[]
        for i in A[:root_count]:
            xs=[w.point('X',y0) for _ in range(3)]
            starts.extend(xs); w.ties.extend(zip(xs,xs[1:]))
            w.dates(i,*[(0,x) for x in xs])
        lists=[[] for _ in range(L0)]; loads=[F(0)]*L0
        for i in A[root_count:]:
            j=min(range(L0),key=lambda j:loads[j]); lists[j].append(i); loads[j]+=gamma[i]
        assert max(loads)<=1-tau/(4*C+5)
        for start,items in zip(starts,lists):
            prev=start
            for i in items:
                y=w.phases[prev]; x=y+ell[i]; right=w.point('X',x); mid=w.point('Y',(x+y)/2)
                w.dates(i,(0,right),(1,mid),(2,prev)); prev=right
        if spare:
            assert term is not None and w.kinds[term]=='I'
            if anchored:
                p=starts[L0]; w.phases[p]=zeta0/10; anchors.add(p)
                assert w.phases[p]<t
                w.ties=[(x,y) for x,y in w.ties if p not in (x,y)]
                for i in A[:root_count]:
                    w.visits[i].sort(key=w.date)
            else: assert y0<t
            for vs in w.visits.values():
                for j,v in enumerate(vs):
                    if v==(2,term): vs[j]=(2,starts[L0])
            # Remove the old insertion without renumbering any point IDs.
            # Turn it into an unused sentinel, then compact all point IDs.
            w.kinds[term]='deleted'
            mapping={i:j for j,i in enumerate(i for i,k in enumerate(w.kinds) if k!='deleted')}
            w.phases=[z for i,z in enumerate(w.phases) if i in mapping]
            w.kinds=[k for k in w.kinds if k!='deleted']
            w.visits={i:[(r,None if p is None else mapping[p]) for r,p in vs] for i,vs in w.visits.items()}
            w.ties=[(mapping[x],mapping[y]) for x,y in w.ties if x in mapping and y in mapping]
            w.cancels={mapping[i] for i in w.cancels}
            anchors={mapping[i] for i in anchors if i in mapping}
    u=10*(n+1)
    assert len(w.phases)<=6*n
    # Exact inequalities before and after perturbation. The pre-word permits
    # coincident boundaries, so compute delay as the intended union lengths.
    preL=(b if disjoint else 0)+(0 if spare else 1-t)
    assert sum(2/q for q in a)-w.J()-preL>=tau
    if anchored:
        # Use the conservative rho from the proof for every fixed wait, even
        # when there are no actual anchor columns (e.g. a slow tail visit).
        d=min(s/u,rho/2)
        anchored_spread(w,anchors,d,s,u)
        lam=u*d/4
    else:
        w.spread(s,u); lam=s/4
    eta=tau/8
    K=100*(100*(C+1)+C+1); dstar=F(1,10) if n%2==0 else lam**2
    P=max(100,K,1/dstar,1/eta,1/lam)
    eps=min(eta*(4*lam)/(200*10**12*(K+1)**2),F(1,4000*P**30))
    # Exercise a positive tail width when the cap permits it.
    remaining=C-sum(abs(q-tg) for tg,q in tagged)
    tail=min(eps/(2*n),remaining/2,abs(tagged[-1][1]-tagged[-1][0])/2) if remaining>0 else F(0)
    actualL=verify_word(w,tagged,lam,eta,C,c,R,tail,dstar)
    assert actualL<=preL+(2*s if anchored else s)
    assert sum(2/q for q in true)-w.J()-actualL>tau/2
    if anchored:
        # Independently recheck with the actual combined (not worst-case) slack.
        z=[F(0)]+sorted(w.phases)+[F(1)]
        margin=min([*wait_slacks(w,true),*(b-a for a,b in zip(z,z[1:]))])
        L=delay_length(w); gain=sum(2/q for q in true)-w.J()
        adaptive_lam=min(F(1,100),u*margin/4)
        adaptive_eta=min(F(1,100),(gain-L)/4)
        assert adaptive_lam>=lam and adaptive_eta>=eta
        verify_word(w,tagged,adaptive_lam,adaptive_eta,C,c,R,tail,dstar)
    if stats is not None:
        stats.update(roots=root_count, rounded=len(rounded), gain=sum(2/q for q in true)-w.J(),
                     S=S, preL=preL, mode=mode, spacing=lam/u, rho=rho)
    return mode,w,tagged,lam,eta,C,c,R,tail,dstar


def main(anchored=False):
    rng=Random(20261211); counts=Counter(); fixture=None
    def run(xs,C,delta=F(1,10000),rich='M'):
        nonlocal fixture
        args=build(xs,C,delta,rich,anchored=anchored); counts[args[0]]+=1
        if args[0]=='M-disjoint': fixture=args
    m=(2,F(19,10))
    # All seven construction modes; slow closed and open; mesh boundaries.
    run([m],1)
    run([m,(1,F(9,10)),(1,F(19,20))],1)
    run([m,(1,F(9,10)),(1,F(101,100))],1)
    run([m,(1,F(3,4)),(1,F(4,5)),(1,F(9,10))],2)
    run([m,(1,F(2,3)),(2,F(1)),(1,F(2)),(2,F(3)),(2,F(30001,10000)),(1,F(3,2)),(2,F(7,4))],6)
    # Near integer S, including all-fast-roots and empty lists.
    for e in (F(0),F(1,10**11),-F(1,10**11)):
        run([m,(1,2/(F(5,2)+e)),(1,F(4,5))],2)
        run([m,(1,2/(3-F(1,10**11)))],1)
    # 35 genuinely separated A witnesses (C=3); optional slow suffix and roots.
    aw=[(1,1-F(2*i,10000)) for i in range(1,36)]
    run(aw,3,rich='A')
    run(aw+[(1,F(10001,10000))],3,rich='A')
    run(aw+[(1,F(7,10))]*4,3,rich='A')
    # A-rich thresholds at S=1 +/- tau and S=2 +/- tau; extra weights
    # stay strictly below one and the original 35 witnesses remain intact.
    base=sum(2/q-2 for _,q in aw)
    tau=F(1,10000)**2/100
    for target in (1-tau, F(1),1+tau,1+2*tau,2-tau,F(2),2+tau):
        k=ceil(target-base)+1
        extra=(target-base)/k
        assert 0<extra<1
        run(aw+[(1,2/(2+extra))]*k,3,rich='A')
    # Explicit cheap step and closed slow chain, not just open suffixes.
    run([m,(1,F(3,2)),(1,F(7,5))],2)
    run([m,(1,F(7,5)),(1,F(6,5))],2)
    # Actual geometric scale separation (stronger than the pairwise premise).
    geo=[(1,1-F(1,8*4**i)) for i in range(25)]
    run(geo,1,F(1,8*4**26),'A')
    pool=[F(1,3),F(2,3),F(2,3)+F(1,10000),F(9,10),F(99,100),F(1),F(10001,10000),F(5,4),F(3,2),F(15001,10000),F(7,4),F(19999,10000),F(2),F(20001,10000),F(5,2),F(3),F(30001,10000),F(4)]
    for _ in range(65):
        xs=[m]
        for j in range(rng.randrange(1,10)):
            q=rng.choice(pool); tag=1 if q<F(3,2) else 2
            if rng.randrange(5)==0: tag=3-tag
            if q!=tag: xs.append((tag,q))
        C=max(1,ceil(sum(abs(q-t) for t,q in xs)),sum(q>t for t,q in xs))
        run(xs,C)
    assert len(counts)==7, counts
    print('Exact rational full-word certificates:',sum(counts.values()),dict(sorted(counts.items())))
    if anchored: return
    # Deliberate invalid words, checked by the independent predicate.
    assert fixture is not None
    _,w,*rest=fixture
    def rejects(bad):
        try: verify_word(bad,*rest)
        except AssertionError: return
        raise AssertionError('negative-control mutation was accepted')
    bad=deepcopy(w); i=min(bad.cancels,key=lambda i:bad.phases[i]); j=min((i for i,k in enumerate(bad.kinds) if k=='I'),key=lambda i:bad.phases[i]); bad.phases[i],bad.phases[j]=bad.phases[j],bad.phases[i]
    try: delay_length(bad)
    except AssertionError: pass
    else: raise AssertionError('delay scan missed reversed event')
    rejects(bad)
    bad=deepcopy(w); bad.phases[1]=bad.phases[0]; rejects(bad)
    bad=deepcopy(w); i=next(iter(bad.visits)); bad.visits[i].pop(); rejects(bad)
    bad=deepcopy(w); i=next(iter(bad.visits)); bad.visits[i][1]=bad.visits[i][0]; rejects(bad)
    # Trimming zero deviations must also reduce u in the populated phase test.
    _,tword,*targs=build([m,m],1,F(1,10000),'M')
    tag,lam,eta,C,c,R,tail,dstar=targs
    assert len(tword.phases)==2
    large_u=10*(100+1)
    tword.phases=[F(1,2)+4*lam*(i+1)/large_u for i in range(2)]
    try: verify_word(tword,*targs)
    except AssertionError: pass
    else: raise AssertionError('untrimmed perturbation scale was accepted')
    # A root's unused X return is idle, not an automatic cancellation.
    _,rword,*rargs=build([m,(1,F(3,4)),(1,F(4,5)),(1,F(9,10))],2,F(1,10000),'M')
    assert 'I' not in rword.kinds
    used={(row,p) for vs in rword.visits.values() for row,p in vs}
    i=next(i for i,k in enumerate(rword.kinds) if k=='X' and (2,i) not in used)
    rword.cancels.add(i)
    try: delay_length(rword)
    except AssertionError: pass
    else: raise AssertionError('automatic cancellation was accepted')
    print('Slow-chain steps/terminals:',dict(sorted(SLOW_MODES.items())))
    print('Negative controls rejected: 6/6 (event reversal, phase collision, missing visit, reused cell, untrimmed u, automatic cancellation)')

if __name__=='__main__': main()
