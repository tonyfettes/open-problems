#!/usr/bin/env python3
"""A three-row construction when more than r exceptions are short."""
from collections import Counter
from fractions import Fraction as F
from random import Random

from check_outer_pressure import deficiency, schedule as previous, verify, windows


def build(D, r, ds, stats, chain):
    """Core with 2*k < 9*r and at least r+1 deadlines in (D,2D)."""
    n = len(ds)-r
    E = ds[r:]
    assert r >= 1 and D >= 7*r and n > 0 and E[0] < 2*D
    t, v = max((j-max(0, b-3*D), max(0, b-3*D)) for j,b in enumerate(E,1))
    q = max(j-t for j,b in enumerate(E,1) if b <= 3*D+3*r+j-t)
    assert 1 <= t and t+q < 2*r and 2*t < 3*r
    # Largest suffix with starts by deadline and returns after q tail slots.
    slack = [min(D, x-D) for x in ds[:r+t]]
    suffix = D
    d = r+t
    for i in range(r+t-1, -1, -1):
        suffix = min(suffix, slack[i]-i)
        if suffix+i >= 1 and slack[i] >= q:
            d = i
    a = r-d
    assert 2*t <= 3*a
    if d:
        witness = next(i for i in range(a+t+1) if slack[d+i-1] < max(i+1,q))
        assert slack[d+witness-1] <= max(witness,q-1)
    u = sum(b < 2*a for b in slack[d:])
    if a >= 2*t:
        stats['rounds'] += 1
        ans = [[3*i+1,3*i+2,3*i+3] for i in range(t)]
        ans += [[3*t+i, D+3*t+i, 2*D+3*t+i] for i in range(1,D-3*t+1)]
        ans += [[D+i,2*D+i,3*D+q+i] for i in range(1,3*t+1)]
        ans += [[3*D+i+(3*t if i>q else 0),3*D+3*t+n-t+i,
                 3*D+3*t+2*(n-t)+i] for i in range(1,n-t+1)]
        return ans

    C,y0 = max((j-max(0,b-2*D-u), max(0,b-2*D-u))
               for j,b in enumerate(E[:t],1))
    w, H = max(0,a-t), max(0,t-a)
    raised = C < w
    if raised:
        C, y0 = w, 0
    P, g = C-w, t-C-H
    G = 3*w+g-H
    R = G+g+P+H
    ctx = (D,r,ds,t,q,a,C,H,P,G,g,u)
    assert G >= u and g >= H and C >= 1 and G+g+H <= 2*a, ctx
    assert G+2*P+H == a+C and R == a+g+w
    assert all(x >= 2*D+u+i for i,x in enumerate(E[C:t],1))
    z = max([0]+[j for j in range(1,g+1) if E[C+j-1] < 2*D+u+G+H+j])
    U = u+z
    S = slack[d:d+a+C]
    beta = F(1,2)-F(2*d,D)
    if not raised:
        assert q+H <= r and (not H or q+H <= 2*a)
        weights = [min(F(1,3), F(D-x,D+x)) for x in S]
        assert sum(weights)+F(U,9)+beta*q+F(H,3) <= F(G,3), ctx
    # All task labels below are relative to the start of the active suffix.
    visits = [[] for _ in range(a+n)]
    first = set(range(1,G+g+H+1))
    used = set()
    # Crossings share an offset between the second and third rows.
    for j in range(1,H+1):
        b = S[-j]
        x = max(g+u+j, D-b+q+u+j)
        assert x <= (D+U)//2 and x <= b and 2*D+x <= E[a+j-1], ctx
        visits[a+C-j] = [D+x,3*D+q+u+j]
        visits[2*a+j-1] = [2*D+x]
        used.add(x)
    avail = [i for i in range(G) if 2*S[i] >= D]
    promoted = avail[:P]
    order = list(range(u))+list(range(a+C,a+C+z))+promoted
    order += list(range(a+C+z,a+C+g))
    selected = set(promoted)
    order += [i for i in range(u,G) if i not in selected]
    slots = (x for x in range(1,D+1) if x not in used)
    sources = {}
    for label in order:
        x = next(slots)
        used.add(x)
        if label < G:
            assert x <= S[label], ctx
            sources[label] = x
            visits[label] = [D+x]
        else:
            assert 2*D+x <= ds[d+label], ctx
            visits[label] = [2*D+x]
    assert len(used) == G+g+H
    active = [i for i in range(P) if S[G+2*i] < D]
    pairs = [(D-S[G+2*i],D-S[G+2*i+1]) for i in range(P)]
    for i in active:
        assert D-2*pairs[i][0] >= 2*(i+1)+U+2*(q+H), ctx
    if H:
        assert 2*S[-H]-D >= 2*(P+1)+U+2*(q+H), ctx
    assert len(avail) >= 3*beta*q+H or not (P or H), ctx
    paths = []
    cur = 0
    if len(promoted) >= len(active):
        paths = [(True, label, [i]) for i,label in zip(active,promoted)]
    else:
        assert 8*(R+q+H) <= 3*D, ctx
        for label in promoted:
            if cur == len(active):
                break
            group = []
            budget = S[label]-R-q-H
            while cur < len(active) and pairs[cur][0] <= budget:
                group.append(cur)
                budget -= pairs[cur][0]
                cur += 1
            if group:
                paths.append((False,label,group))
            else:
                paths.append((True,label,[cur]))
                cur += 1
        assert cur == len(active), ctx
    paths.sort(key=lambda row: not row[0])
    # Reassign promoted sources in path order.
    promoted = [p[1] for p in paths]+promoted[len(paths):]
    loc = sorted(sources[k] for k in promoted)
    for k,x in zip(promoted,loc):
        sources[k] = x
        visits[k] = [D+x]
    final = sources.copy()
    tailjobs = []

    def put(i,x,y):
        A,B = pairs[i]
        assert x not in first and x not in used and y+A <= x <= D-B, ctx
        used.add(x)
        first.add(x)
        k = G+2*i
        visits[k] = [x,2*D+y]
        visits[k+1] = [D+x]
        tailjobs.append((y,k+1))

    for pathno,(special,k,group) in enumerate(paths,1):
        if special:
            x = (D+U)//2+pathno
            put(group[0],x,sources[k])
            final[k] = x
    if any(not path[0] for path in paths):
        bound = 0
        while bound+1 in used:
            bound += 1
        assert bound >= max(sources.values()), ctx
        skip = q+H
        while skip:
            bound += 1
            skip -= int(bound not in used)
        for special,k,group in paths:
            if special:
                continue
            y = sources[k]
            x = bound
            for i in group:
                x += pairs[i][0]
                while x in used:
                    x += 1
                put(i,x,y)
                y = x
            final[k] = y
    x = D
    for i in range(len(active),P):
        while x in used or x in first:
            x -= 1
        put(i,x,x)
    # Finish guards in row three, then order returns by predecessor.
    for i in range(G):
        visits[i].append(2*D+final[i])
        assert final[i] <= sources[i]+S[i], ctx
        if i < u:
            visits[i].append(3*D+q+i+1)
        else:
            tailjobs.append((final[i],i))
    assert len(used) == len(first) == R
    for rank,(y,k) in enumerate(sorted(tailjobs),u+1):
        day = 3*D+q+H+rank
        assert day-visits[k][-1] <= S[k]+D, ctx
        visits[k].append(day)
    for i in range(P):
        visits[G+2*i].append(3*D+q+H+G+P+i+1)
    for i in range(t,n):
        visits[a+i] = [3*D+i-t+1+(a+C if i >= t+q else 0)]
    tail = [G+2*i+1 for i in range(P)]+list(range(G+2*P,a+C))
    tail += list(range(a+C,a+n))*2
    for day,label in enumerate(tail,3*D+a+C+n-t+1):
        visits[label].append(day)
    common = [[i,w+i,2*w+i] for i in range(1,w+1)]
    # Each early common pair gets the row-two offset of an early outer.
    for i,k in enumerate(range(a+C,a+C+g),1):
        x = visits[k][0]-2*D
        assert x <= 3*w+g+i,ctx
        common.append([3*w+i,3*w+g+i,D+x])
    assert len(common) == w+g,ctx
    # Sorted complements preserve the common gap bound.
    X = [i for i in range(1,D+1) if i not in first]
    Y = [i for i in range(1,D+1) if i not in used]
    common += [[x,D+y,2*D+y] for x,y in zip(X,Y)]
    assert len(common) == D-a, ctx
    stats['ordinary'] += 1
    multi = any(len(p[2])>1 for p in paths)
    for key,b in [('positive pair',active), ('paths >1',multi),
                  ('cross + paths >1', H and multi),
                  ('cross + paths >1 + q + z', H and multi and q and z),
                  ('raised C', raised),
                  ('zero pair', len(active)<P), ('special', any(p[0] for p in paths)),
                  ('cross',H),('early long',z),('tail firsts',q),('discard',d)]:
        stats[key] += bool(b)
    # Give the inactive exceptions the earliest common-style triples.
    answer = common[d:]+common[:d]+visits
    if chain:
        periods = (D,)*(D-r)+ds
        anchors = [days[1] for days in answer]
        donors = [D-a+k for k in range(a+t) if visits[k][1] > 3*D]
        assert len(donors) == t-w+H, ctx
        stats['chains'] += 1
        stats['releases'] += len(donors)
        stats['chains with paths >1'] += multi
        stats['chains with crossings'] += H > 0
        for count in range(len(donors)+1):
            if count:
                # Reverse one release. Only the donor anchor changes.
                k = donors[count-1]
                day = answer[D-r-count][2]
                assert day > 3*D-2*a
                anchors[k] = day
                x, _, y = answer[k]
                assert 0 < day-x <= periods[k] and 0 < y-day <= periods[k]
            assert sum(b <= 3*D+v for _,b in windows(periods,anchors)) == 3*D+v+count
            assert deficiency(periods,anchors) == count
    return answer


def schedule(D,r,ds,stats=None,chain=False):
    """Sorted exceptional deadlines. Optionally audit ordinary core exchanges."""
    if stats is None:
        stats = Counter()
    assert D >= 1 and r >= 0
    if r == 0:
        assert not ds
        return [[i,D+i,2*D+i] for i in range(1,D+1)]
    assert D>=7*r and tuple(sorted(ds))==ds and all(x>D for x in ds)
    assert sum(F(D,x) for x in ds)<=r
    k = len(ds)
    while 2*k >= 9*r:
        assert ds[k-1] >= 3*(D-r+k)-2
        k -= 1
    if k < len(ds):
        stats['peeled'] += 1
    if k<=r or ds[r]>=2*D:
        stats['previous'] += 1
        answer = previous(D,r,ds[:k])
    else:
        answer = build(D,r,ds[:k],stats,chain)
        verify(D,r,ds[:k],answer)
    for _ in range(k,len(ds)):
        x = 3*len(answer)
        answer.append([x+1,x+2,x+3])
    verify(D,r,ds,answer)
    return answer


def test():
    from itertools import combinations_with_replacement
    rng = Random(4321)
    cases, stats = Counter(), Counter()

    def check(name, D, r, ds):
        cost = sum(F(D,x) for x in ds)
        if cost > r:
            return
        cases[name] += 1
        cases['density one'] += cost == r
        cases['density >= 0.999'] += 1000*(cost+D-r) >= 999*D
        audit = r <= 60 and (cases[name] % 31 == 1 or name == 'boundary')
        schedule(D,r,ds,stats,chain=audit)

    # Exhaust the indicated mixed grid, with repetitions.
    for r in range(2,6):
        D = 7*r
        alphabet = (D+1,4*D//3,3*D//2,2*D-1,2*D,3*D-1,3*D+1,40*D)
        for k in range(r+1,2*r+4):
            for ds in combinations_with_replacement(alphabet,k):
                if ds[r] < 2*D:
                    check('grid',D,r,ds)

    check('old',7,0,())
    check('old',7,1,())
    check('boundary',84,12,(167,)*18+(170,)+(252,)*6+(253,))
    for r in range(2,61):
        D = 7*r
        check('old',D,r,(2*D,)*(2*r))
        check('old',D,r,(2*D-1,)*r+(3*D,)*r)
        # Exact density one. Vary the number of columns shared by pairs.
        for j in range(1,r):
            check('exact',D,r,(7*(r+j),)*(r+j))
        check('boundary',D,r,(2*D-1,)*(2*r-1)+(100*D,)*(4*r))
        check('boundary',D,r,(2*D-1,)*(r+1)+(3*D+1,)*(r+1))
    for h in range(1,31):
        r = 30*h
        D = 7*r
        ds = (2*D-1,)*(49*h)+(2*D+2*h,)*h+(3*D,)*(12*h)+(3*D+h,)*h
        check('boundary',D,r,ds)

    for _ in range(30000):
        r = rng.randint(3,55)
        D = rng.randint(7*r,12*r)
        j = rng.randint(1,r-1)
        k = rng.randint(0,r-j)
        s = [rng.choice([D+1,D+j,D+r,3*D//2,2*D-1])
             for _ in range(rng.randint(0,r-j))]
        s += [rng.choice([rng.randint(3*D//2,2*D-1),2*D-1])]*(r+j-len(s))
        s += [rng.choice([2*D,2*D+1,2*D+r,3*D-1,3*D+1,10*D])]*k
        s += [rng.choice([3*D-1,3*D+2,200*D])]*rng.randint(0,r)
        # Tighten half the profiles with one more admissible integer period.
        if rng.randrange(2):
            rem = r-sum(F(D,x) for x in s)
            if rem > 0:
                s.append(max(D+1,-(-D//rem)))
        check('seeded',D,r,tuple(sorted(s)))
    print('total',sum(cases[x] for x in ('grid','exact','boundary','seeded','old')))
    print('instances',dict(cases))
    print('branches',dict(stats))
    assert stats['cross + paths >1 + q + z'] and stats['peeled']


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    test()
