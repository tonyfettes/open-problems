#!/usr/bin/env python3
"""Independent, labeled checks for hall_vacancy_transport.md."""
from collections import deque
from fractions import Fraction
from itertools import combinations


def req(row):
    r = sorted(row)
    return max(b-a for a, b in zip([0]+r, r))


def ext(d, pair, T):
    return {x for x in range(1,T+1) if x not in pair and req((*pair,x)) <= d}


def audit(ds, rows, hole):
    assert sorted(t for row in rows for t in row) == [t for t in range(1,3*len(ds)+1) if t!=hole]
    assert sum(len(r)==2 for r in rows)==1
    for d,r in zip(ds,rows):
        assert req(r)<=d if len(r)==3 else ext(d,r,3*len(ds))


def moves(ds, rows, hole):
    T=3*len(ds); k=next(i for i,r in enumerate(rows) if len(r)==2)
    for t in ext(ds[k],rows[k],T):
        if t==hole:
            yield None; continue
        j=next(i for i,r in enumerate(rows) if t in r)
        new=list(rows); new[k]=tuple(sorted((*rows[k],t))); new[j]=tuple(x for x in rows[j] if x!=t)
        yield tuple(new),hole
    for i,r in enumerate(rows):
        if i==k: continue
        for t in r:
            newrow=tuple(sorted((set(r)-{t})|{hole}))
            if req(newrow)<=ds[i]:
                new=list(rows); new[i]=newrow
                yield tuple(new),t


def main():
    ds=(2,4,5); x=(1,4,7)
    assert sum(Fraction(1,d) for d in ds)==Fraction(19,20)
    for y,expected in [((2,5,8),5),((3,6,9),6)]:
        u=set(x+y)
        assert min(req(u-set(r)) for r in combinations(sorted(u),3) if req(r)<=2)==expected
    ds=(3,4,4,6); assert sum(Fraction(1,d) for d in ds)==1
    start=((3,8),(1,5,9),(2,6,10),(4,7,11)); hole=12
    relaxed=((4,8,12),(1,5,9),(2,6,10),(3,7,11))
    assert sorted(t for r in relaxed for t in r)==list(range(1,13))
    assert all(req(r)<=d for r,d in zip(relaxed,(4,4,4,6)))
    assert req(relaxed[0])==4
    todo=deque([(start,hole)]); seen=set(todo)
    while todo:
        rows,q=todo.popleft(); audit(ds,rows,q)
        for nxt in moves(ds,rows,q):
            assert nxt is not None
            if nxt not in seen: seen.add(nxt); todo.append(nxt)
    assert len(seen)==6
    assert {q for _,q in seen}=={11,12}
    # Swaps and transfers on labeled rows, no equal-class relabeling.
    rows=[set(r) for r in start]
    for action,i,j,a,b in [('swap',1,3,1,4),('take',0,1,5,0),('swap',0,2,3,2),('take',1,0,8,0),('swap',2,3,6,7),('take',0,3,1,0)]:
        if action=='swap':
            assert len(rows[i])==len(rows[j])==3 and a in rows[i] and b in rows[j]
            rows[i].remove(a); rows[j].remove(b);rows[i].add(b);rows[j].add(a)
        else:
            assert len(rows[i])==2 and len(rows[j])==3 and a in rows[j]
            rows[j].remove(a); rows[i].add(a)
        audit(ds,tuple(tuple(sorted(r)) for r in rows),hole)
    rows[3].add(hole)
    assert sorted(t for r in rows for t in r)==list(range(1,13))
    assert all(req(r)<=d for d,r in zip(ds,rows))
    print('two helper thresholds, closed six-state component, seven-step escape: OK')

if __name__=='__main__': main()
