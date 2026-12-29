#!/usr/bin/env python3
"""Check the constructive legal-pair promotion / short-window obstruction."""
from collections import Counter
from fractions import Fraction
from random import Random


def legal(row, d):
    row = sorted(row)
    return len(row) == len(set(row)) and max([row[0]] + [b-a for a,b in zip(row,row[1:])]) <= d


def progress(rows, ds):
    """Produce a direct finish/promotion, an equal-level improvement, or a load witness."""
    k = next(i for i, r in enumerate(rows) if len(r)==2)
    d = ds[k]; x,y = sorted(rows[k]); T = 3*len(ds)
    assert legal(rows[k],d)
    owner = {t:i for i,r in enumerate(rows) for t in r}
    assert len(owner)==T-1
    b=y+d
    for t in range(1,min(b,T)+1):
        if t not in owner:
            return 'finish',t
        j=owner[t]
        if ds[j]>d:
            return 'raise',j,t
    assert b<T
    for j,r in enumerate(rows):
        if j==k or ds[j]!=d:continue
        for t in r:
            if t>b:continue
            kept=tuple(v for v in r if v!=t)
            if legal(kept,d) and max(kept)>y:
                return 'one',j,t
    if y<d:
        for j,r in enumerate(rows):
            if j==k or ds[j]!=d:continue
            f,m,l=sorted(r)
            if y<f<=d<m<=b:
                return 'two',j,f
    short=sum(d0<d and y<t<=b for t,i in owner.items() for d0 in [ds[i]])
    m=ds.count(d)
    assert short>=d-m+1
    return 'witness',short


def apply(rows,ds,move):
    k=next(i for i,r in enumerate(rows) if len(r)==2)
    kind=move[0]
    if kind=='finish':
        r=list(rows);r[k]=tuple(sorted(r[k]+(move[1],)))
        assert all(legal(s,d) for s,d in zip(r,ds))
        return tuple(r)
    if kind=='witness':return None
    _,j,t=move
    r=list(rows);old=rows[k];r[k]=tuple(sorted(old+(t,)));r[j]=tuple(x for x in rows[j] if x!=t)
    assert legal(r[k],ds[k])
    if kind=='two':
        y=max(old);r[j]=tuple(sorted(r[j]+(y,)));r[k]=tuple(x for x in r[k] if x!=y)
        assert legal(r[j],ds[j]) and legal(r[k],ds[k]) and max(r[k])>y
    elif kind=='one':
        assert ds[k]==ds[j] and legal(r[j],ds[j]) and max(r[j])>max(old)
    else:assert ds[j]>ds[k]
    assert sorted(sum(r,()))==sorted(sum(rows,()))
    return tuple(r)


def test():
    rng=Random(71122026); counts=Counter(); valid=0
    # Independently generate legal triples by a random partition, then set the
    # deadline to its exact requirement or increase it.  The deficient pair
    # is chosen from a legal full word by deleting its last date.
    for _ in range(50000):
        n=rng.randint(2,12); T=3*n
        word=list(range(1,T+1));rng.shuffle(word)
        r=[tuple(sorted(word[i:i+3])) for i in range(0,T,3)]
        ds=[max(row[0],row[1]-row[0],row[2]-row[1])+rng.randrange(0,4) for row in r]
        k=rng.randrange(n);r[k]=r[k][:2]
        if sum((Fraction(1,d) for d in ds),Fraction())>1:continue
        valid+=1;rows=tuple(r);ds=tuple(ds);d=ds[k]
        for _ in range(2*d+1):
            move=progress(rows,ds);counts[move[0]]+=1
            if move[0]=='witness':
                assert d!=min(ds)
                break
            nxt=apply(rows,ds,move)
            if move[0] in ('finish','raise'):break
            rows=nxt
        else:raise AssertionError('no finite progress')
    # Explicit two-transfer case; the shortest class has m=3<D=4.
    ds=(4,4,4,16);rows=((1,2),(3,5,9),(4,6,10),(7,8,12))
    assert sum(Fraction(1,d) for d in ds)<=1
    move=progress(rows,ds);assert move[0]=='two';apply(rows,ds,move)
    counts['two_regression']+=1
    ds=(4,4,4,16);rows=((1,2),(3,5,6),(4,7,8),(9,10,11))
    assert sum(Fraction(1,d) for d in ds)<=1
    move=progress(rows,ds);assert move[0]=='one';apply(rows,ds,move)
    counts['one_regression']+=1
    print('random density-one starts',valid,'certificate counts',dict(counts))


if __name__=='__main__':test()
