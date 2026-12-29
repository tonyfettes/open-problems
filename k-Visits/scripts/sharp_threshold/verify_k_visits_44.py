#!/usr/bin/env python3
"""Replay the k >= 44 classification, taking the pinned upstream ZIP as input."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
from fractions import Fraction as Q
from math import ceil
from collections import Counter
import json

root=Path(__file__).resolve().parents[2] / "data" / "sharp_threshold"
P=Q(5,6); BE=Q(17,20); CAP=P+Q(1,88)
if not __debug__:
    raise SystemExit("run this verifier without Python optimization")
parser = ArgumentParser(description=__doc__)
parser.add_argument("upstream_zip", type=Path, help="FanShuwi's pinned proofs-and-certificates.zip")
args = parser.parse_args()
with ZipFile(args.upstream_zip) as archive:
    data = archive.read("large-quotas/two-visits/stability/min3-certificate.json")
assert sha256(data).hexdigest() == "bc2e4e0d4f75c15d912a0992810cfbc2dc1bec2d7e3fd3c9b1be1b9e2b8f2ecc"
R = json.loads(data)
X=json.loads((root/'k_visits_44_supplement.json').read_text())
def rho(ds):return sum((Q(1,d) for d in ds),Q(0))
def unbounded_word(word,core):
    n=len(word)
    alphabet='ABCDEFG'
    assert len(core)<=len(alphabet)
    assert set(word)-{'H'}==set(alphabet[:len(core)])
    holes=[int(x=='H') for x in word]
    for c,d in zip(alphabet,core):
        q=[i for i,x in enumerate(word) if x==c]
        assert all(b-a<=d for a,b in zip(q,q[1:]+[q[0]+n]))
    def slots(d):
        a,b=divmod(d,n); return a*sum(holes)+min(sum((holes+holes)[i:i+b]) for i in range(n))
    return n,sum(holes),slots

stats=Counter();used=set()
def check(core,L):
    key=','.join(map(str,core))
    spare=CAP-rho(core)
    assert spare>0, (key, "check cap equality separately")
    L=max(L,ceil(1/spare))
    rec=X[key] if key in X else R[key];kind=rec['type']
    if key in X:used.add(key)
    stats[kind]+=1
    if kind=='obstruction':
        assert core==(3,4,7,9)
        return
    if kind in ('word','wordsplit','finite'):
        n,h,g=unbounded_word(rec['word'],core)
        if kind=='finite':
            assert core == (3, 4, 7, 15, 20) and rho(core) - P == Q(1, 105)
            # This core is absent for k >= 54, since then b_k > 105.
            assert spare * (53 * len(core) + 1) <= 1
            return
        f=spare/P
        if kind=='word':
            assert Q(h,n)>=f and all(Q(g(d),d)>=f for d in range(L,L+n))
            return
        assert Q(h,n)>f
        end=max(L,ceil(h/(Q(h,n)-f)))
        cutoff = 1 + max((d for d in range(L, end) if Q(g(d), d) < f), default=L-1)
        for d in range(L, cutoff):
            check(core + (d,), max(d, 5))
        return
    assert kind=='split'
    mn=rec['minimum'];assert mn in (1,4)
    act=list(core);rate=Q(1);loss=Q(0)
    for a,m in rec['filters']:
        assert 1<=m<a and act.count(a)>=m
        for _ in range(m):act.remove(a)
        fac=Q(a-m,a)
        act=[(a-m)*d//a for d in act]
        rate,loss=fac*rate,fac*loss+Q(a-1,a)
    assert all(d>=mn for d in act)
    rem=(P if mn==1 else BE)-rho(act)
    assert rem>0 and rate>spare/rem
    lim=max(L,ceil(loss/(rate-spare/rem)),ceil((mn+loss)/rate))
    cutoff = L
    for d in range(L, lim):
        target = d
        for a, m in rec['filters']:
            target = (a-m)*target//a
        if target < mn or target*rem < d*spare:
            cutoff = d + 1
    for d in range(L, cutoff):
        check(core + (d,), max(5, d))

def finite_template_checks():
    # Cases not covered by the minimum-three certificate.
    assert CAP < BE and CAP < 1
    assert (CAP-Q(1,2))*Q(7,3) <= P
    assert CAP < Q(1,2)+Q(1,5)+Q(1,6)
    assert CAP < Q(1,2)+2*Q(1,5)
    assert Q(1,2)+(CAP-Q(1,2)-Q(1,5))*Q(9,4) <= P
    rho257=rho((2,5,7));assert rho257-P==Q(1,105)
    assert (CAP-rho257)*(3*53+1)<=1
    unbounded_word('ABAC',(2,5,7))
    assert CAP < 2*Q(1,3)+Q(1,5)
    assert (CAP-2*Q(1,3))*4<=P
    p,h,g=unbounded_word('ABDABC',(3,4,7,9))
    assert rho((3,4,7,9))-P==Q(1,252)
    assert (3*44+1)*(Q(1,88)-Q(1,252))<=1
    assert (3*45+1)*(Q(1,89)-Q(1,252))<=1
    # The odd-denominator relaxation decreases on k>=45.
    # On the core word A occurs in columns 1 and 4, then the same every 6 days.
    assert p==6 and h==0 and 'ABDABC'[0::3]=='AA'

if __name__=='__main__':
    check((3,),4)
    assert used==set(X)
    finite_template_checks()
    assert sum(stats.values()) == 375 and len(used) == 272
    print('Verified at',CAP,':',sum(stats.values()),dict(stats),'; supplement:',len(used))
