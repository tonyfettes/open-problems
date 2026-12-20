#!/usr/bin/env python3
"""Independent exhaustive checks of the prefix-background promotion lemma."""
from itertools import combinations_with_replacement, permutations
from collections import deque


def matchable(windows, slots):
    """Independent subset matching, not the prefix formula."""
    reachable = {0}
    for w in windows:
        reachable = {r | (1 << u) for r in reachable for u in slots
                     if u in w and not (r >> u & 1)}
        if not reachable:
            return False
    return bool(reachable)


def prefixes(n):
    return [frozenset(range(1, j + 1)) for j in range(n + 1)]


def intervals(n):
    return [frozenset(range(l, r + 1)) for l in range(1, n + 1)
            for r in range(l, n + 1)] + [frozenset()]


def test_rank(maxn=5):
    background_count = tested = core_count = core_transfers = 0
    for n in range(2, maxn + 1):
        slots = frozenset(range(1, n + 1))
        ps, ins = prefixes(n), intervals(n)
        for cuts in combinations_with_replacement(range(1, n + 1), n - 2):
            bg = [ps[c] for c in cuts]
            if not matchable(bg, slots):
                continue
            background_count += 1
            p = max(j for j in range(n + 1) if sum(c <= j for c in cuts) == j)
            exposable = {u for u in slots if matchable(bg, slots - {u})}
            assert exposable == set(range(p + 1, n + 1))
            for x in ins:
                for y in ins:
                    predicted = bool((x & y) & set(range(p + 1, n + 1)))
                    actual = bool((x & y) & exposable)
                    assert predicted == actual
                    tested += 1
        # One arbitrary deficient interval X, all other windows prefixes.
        for cuts in combinations_with_replacement(range(1, n + 1), n - 1):
            bg = [ps[c] for c in cuts]
            if not matchable(bg, slots):
                continue
            p = max(j for j in range(n + 1) if sum(c <= j for c in cuts) == j)
            for x in ins:
                windows = [x] + bg
                complete = matchable(windows, slots)
                assert complete == bool(x & set(range(p + 1, n + 1)))
                if complete or not x:
                    continue
                witnesses = []
                for m in range(1 << n):
                    ss = frozenset(i for i in slots if m >> (i-1) & 1)
                    if sum(w <= ss for w in windows) - len(ss) == 1:
                        witnesses.append(ss)
                assert witnesses
                k = frozenset.intersection(*witnesses)
                assert k == ps[len(k)] and len(k) >= 1
                core_count += 1
                for i, y in enumerate(bg):
                    if not y <= k:
                        continue
                    other = bg[:i] + bg[i+1:]
                    actual = any(matchable(other, slots - {u}) for u in x & y)
                    assert actual == bool(x & y)
                    core_transfers += 1
    print('backgrounds', background_count, 'interval pairs', tested,
          'nonempty deficient charts', core_count, 'core transfers', core_transfers)


def req(row):
    r = sorted(row)
    return max([r[0]] + [b-a for a,b in zip(r,r[1:])])


def test_tightening_counterexample():
    ds = (2,4,4)
    start = ((1,2),(3,6,7),(4,8,9))
    E = set(range(1,10))
    relaxed = (start[0]+(5,),) + start[1:]
    assert req(relaxed[0]) == 3 and all(req(r) <= d for r,d in zip(relaxed[1:],ds[1:]))
    assert sorted(sum(relaxed,())) == list(range(1,10))
    def neighbors(r, restrict):
        k = next(i for i,x in enumerate(r) if len(x)==2)
        hole, = E-set(sum(r,()))
        if req(r[k]+(hole,)) <= ds[k]:
            yield None
        full = [i for i in range(3) if i!=k]
        for i in full:
            for a in r[i]:
                kept = tuple(t for t in r[i] if t!=a)
                if ds[i]>=ds[k] and req(r[k]+(a,))<=ds[k]:
                    if not (restrict and ds[i]>ds[k] and req(kept)>ds[i]):
                        u=list(r);u[k]=r[k]+(a,);u[i]=kept
                        yield tuple(tuple(sorted(x)) for x in u)
                if req(kept+(hole,))<=ds[i]:
                    u=list(r);u[i]=kept+(hole,)
                    yield tuple(tuple(sorted(x)) for x in u)
        i,j=full
        for a in r[i]:
            for b in r[j]:
                v=tuple(t for t in r[i] if t!=a)+(b,)
                w=tuple(t for t in r[j] if t!=b)+(a,)
                if req(v)<=ds[i] and req(w)<=ds[j]:
                    u=list(r);u[i]=v;u[j]=w
                    yield tuple(tuple(sorted(x)) for x in u)
    def escape(restrict):
        seen={start};q=deque([start])
        while q:
            r=q.popleft()
            for s in neighbors(r,restrict):
                if s is None:return True,len(seen)
                if s not in seen:seen.add(s);q.append(s)
        return False,len(seen)
    assert escape(False)[0]
    bad, count=escape(True)
    assert not bad
    # A three-step monotone escape deliberately enters the late-pair type.
    final=((1,3,5),(2,6,7),(4,8,9))
    assert sorted(sum(final,()))==list(range(1,10))
    assert all(req(r)<=d for r,d in zip(final,ds))
    print('legal-pair-only promotion trap:', count, 'states; ordinary monotone escape: OK')


if __name__ == '__main__':
    test_rank()
    test_tightening_counterexample()
