#!/usr/bin/env python3
"""Mixed deadlines: proved band, exact interval lift, and template obstructions."""

import argparse
from collections import Counter
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import combinations, permutations
from math import ceil, lcm
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "2-Visits" / "scripts"))
from density_schedule import schedule  # noqa: E402


def replay(D, r, ds, word):
    periods = (D,) * (D-r) + ds
    assert len(word) == 3*len(periods)
    counts = [0]*len(periods)
    last = [0]*len(periods)
    for day, job in enumerate(word, 1):
        assert 0 <= job < len(periods)
        assert 0 < day-last[job] <= periods[job], (D, r, ds, day, job, last[job])
        counts[job] += 1
        last[job] = day
    assert counts == [3]*len(periods)


def core(D, r, ds):
    k = len(ds)
    while k and ds[k-1] >= 3*(D-r+k)-2:
        k -= 1
    return ds[:k]


def interval_match(intervals, D):
    """Exact matching of integer intervals to distinct columns 1,...,D.

    Input entries are (inclusive lower, inclusive upper, label).
    None means no matching, not a failed heuristic.
    """
    if any(lo > hi or lo < 1 or hi > D for lo, hi, _ in intervals):
        return None
    ordered = sorted(intervals)
    pending = []
    p = 0
    out = {}
    for x in range(1, D+1):
        while p < len(ordered) and ordered[p][0] <= x:
            _, hi, label = ordered[p]
            heappush(pending, (hi, label))
            p += 1
        if pending:
            hi, label = heappop(pending)
            if hi < x:
                return None
            out[label] = x
    return out if len(out) == len(ordered) else None


def base(D, r, ds):
    """The actual upstream two-visit solver, with common pairs rematched by rank."""
    c = D-r
    k = len(ds)
    m = k-2*r
    assert m > 0 and ds[r] >= 2*D
    v = [F(D, d) for d in ds]
    w = [F(D, d-D) for d in ds]
    delta = r-sum(w[r:])
    star = w[r]
    assert delta == ((1+star)*(r-sum(v))
                     + sum((1-x)*(y-star) for x, y in zip(v[:r], w[:r]))
                     + sum(x*(star-y) for x, y in zip(v[r:], w[r:]))) >= 0
    word = [i if i < c else i+r for i in schedule([D]*c+[d-D for d in ds[r:]])]
    where = [[] for _ in range(c+k)]
    for day, job in enumerate(word, 1):
        where[job].append(day)
    a = sorted(x for x, _ in where[:c])
    b = sorted(y for _, y in where[:c])
    for i, (x, y) in enumerate(zip(a, b)):
        assert 1 <= x <= D and 1 <= y-x <= D
        word[x-1] = word[y-1] = i
    assert len(word) == 2*(D+m)
    for j in range(D, c+k):
        x, y = where[j]
        assert y > D and max(x, y-x) <= ds[j-c]-D
    assert sum(i >= D for i in word[:D+2*m]) <= r
    return word, a, b


def middle_intervals(D, r, ds, W, order, cut=None):
    c = D-r
    cut = D if cut is None else cut
    return [(max(1, 3*D+W+j-cut-ds[i]), min(D, ds[i]-cut), c+i)
            for j, i in enumerate(order, 1)]


def common_intervals(D, a, b, cut=None):
    cut = D if cut is None else cut
    intervals = []
    for i, (x,y) in enumerate(zip(a,b)):
        if y <= cut:
            lo, hi = 1, min(D, D-cut+y)
        elif x <= cut:
            lo, hi = y-cut, min(D, D-cut+x)
        else:
            lo, hi = x-cut, D-cut
        intervals.append((lo,hi,i))
    return intervals


def tail(D, r, ds, order):
    c = D-r
    # The middle third visits retain the second-visit order.
    return ([c+i for i in order] + list(range(D, c+len(ds)))
            + [c+i for i in order])


def lift_large(D, r, ds, data, cols, order, cut=None):
    cut = D if cut is None else cut
    word, _, _ = data
    assert len(cols) == D and set(cols.values()) == set(range(1, D+1))
    middle = [None]*D
    for i, x in cols.items():
        middle[x-1] = i
    return word[:cut]+middle+word[cut:]+tail(D, r, ds, order)


def lift_small(D, r, ds, cols, order):
    """Fixed columns with outer labels on rows 1 and 3; delete dummy dates."""
    c = D-r
    assert r < len(ds) <= 2*r and len(cols) == r
    row = [None]*D
    middle = [None]*D
    for i, x in cols.items():
        middle[x-1] = i
        outer = D+i-c
        if outer < c+len(ds):
            row[x-1] = outer
    common = iter(range(c))
    for x, i in enumerate(middle):
        if i is None:
            row[x] = middle[x] = next(common)
    return [i for i in row+middle+row+tail(D, r, ds, order) if i is not None]


def early_exclusion(D, r, ds, A, stronger):
    """Sufficient rank condition from the extended early-reservation lemma."""
    m = len(ds)-2*r
    t = 2*m+A
    if t > D-2*r or t > 5*ceil(F(4*m,5)):
        return False
    h = A if stronger else 0
    if not 0 <= h <= r:
        return False
    return ds[2*r-h] > 2*D+t+m+h-1


def shifted_columns(D, r, ds, data, A):
    """Construct at cut D-A when E(D+W+A) <= r-A."""
    assert 1 <= A <= r
    W = 2*(len(ds)-2*r)
    word,a,b = data
    c = D-r
    cut = D-A
    assert sum(i >= D for i in word[:D+W+A]) <= r-A
    cols = {i:x-cut for i,x in enumerate(a) if x>cut}
    # Common seconds in the last A old first-row positions also have
    # a forced legal choice there, on a label distinct from the late firsts.
    for i,y in enumerate(b):
        if cut < y <= D:
            assert i not in cols and a[i] <= cut
            cols[i] = y-cut
    free = sorted(set(range(1,A+1))-set(cols.values()))
    early = [i for i,y in enumerate(b) if y<=cut]
    assert len(early) >= len(free)
    cols.update(zip(early,free))
    assert len(cols) == A and set(cols.values()) == set(range(1,A+1))
    remaining = [i for i in range(c) if i not in cols]
    for j,i in enumerate(remaining,1):
        cols[i] = max(A+j,b[i]-cut)
    x = sorted(set(range(1,D+1))-set(cols.values()))
    assert len(x) == r and all(v >= W+2*A+j for j,v in enumerate(x,1))
    cols.update((c+j,v) for j,v in enumerate(x))
    return cols


def proved_columns(D, r, ds, data):
    """Return (cut, columns) for the analytic conditions in the note."""
    k = len(ds)
    c = D-r
    s = sum(d < 2*D for d in ds)
    A = max(0, 2*D-ds[0])
    if k <= 2*r:
        if A+r <= D and 2*A+s <= D:
            return D, {c+i: A+i+1 for i in range(r)}
        return None
    m = k-2*r
    t = 2*m+A
    word,a,b = data
    if (early_exclusion(D,r,ds,A,False)
            and all(2*D-d <= r-j for j,d in enumerate(ds[:s],1))):
        assert sum(i >= D for i in word[:D+t]) <= r
        p = [max(i, y-D) for i, y in enumerate(b, 1)]
        assert all(x <= y for x, y in zip(p, a))
        x = sorted(set(range(1, D+1))-set(p))
        assert len(x) == r and all(v >= t+j for j, v in enumerate(x, 1))
        return D, dict(enumerate(p+x))
    if 1 <= A <= r and early_exclusion(D,r,ds,A,True):
        return D-A, shifted_columns(D,r,ds,data,A)
    return None


def uniform_band(D, r, ds):
    k = len(ds)
    if k <= r:
        return True
    A = max(0, 2*D-ds[0])
    s = sum(d < 2*D for d in ds)
    if k <= 2*r:
        return A+r <= D and 2*A+s <= D
    m = k-2*r
    fixed = (A <= min(D-2*r-2*m, 2*m, (m+43)//9)
             and all(2*D-d <= r-j for j,d in enumerate(ds[:s],1)))
    shifted = (s == r and 1 <= A <= min(r,D-2*r-2*m,2*m)
               and 88*A < 29*m+79)
    return fixed or shifted


def test(D, r, ds, stats, failures, permute=False):
    assert 0 < r and D >= 7*r and tuple(sorted(ds)) == ds
    assert all(d > D for d in ds) and sum(F(D, d) for d in ds) <= r
    assert sum(d < 2*D for d in ds) <= r
    orig = ds
    ds = core(D, r, ds)
    c = D-r
    k = len(ds)
    stats["profiles"] += 1
    one_below = not orig or orig[0] >= 2*D-1
    stats["one-below theorem"] += one_below
    stats["one-below full r"] += one_below and sum(d<2*D for d in orig)==r
    restore = [i for i in range(c+k, c+len(orig)) for _ in range(3)]
    stats["append"] += bool(restore)
    if k <= r:
        replay(D, r, orig, list(range(c+k))*3+restore)
        stats["three rounds"] += 1
        return
    W = max(0, 2*(k-2*r))
    data = base(D, r, ds) if k > 2*r else None
    stats["large" if data else "small"] += 1
    order = tuple(range(r))
    proved = proved_columns(D, r, ds, data)
    band = uniform_band(D, r, ds)
    stats["uniform band"] += band
    if one_below:
        assert band, (D,r,orig,ds)
    if band:
        assert proved is not None, (D, r, ds)
    if proved is not None:
        cut, cols = proved
        word = (lift_large(D, r, ds, data, cols, order, cut) if data
                else lift_small(D, r, ds, cols, order))
        replay(D, r, orig, word+restore)
        stats["proved"] += 1
        stats["proved shifted"] += cut != D
    fixed = common_intervals(D, *data[1:]) if data else []
    intervals = middle_intervals(D, r, ds, W, order)
    exact = interval_match(fixed+intervals, D)
    if exact is not None:
        word = (lift_large(D, r, ds, data, exact, order) if data
                else lift_small(D, r, ds, exact, order))
        replay(D, r, orig, word+restore)
        stats["interval matched"] += 1
        stats["interval beyond proved"] += proved is None
        return
    # If sorted second-visit deadlines 2e_j are too early, no ordering
    # of one middle first plus a second in the prescribed tail can work.
    empty = any(2*d < 3*D+W+j for j, d in enumerate(ds[:r], 1))
    assert empty == any(lo > hi for lo, hi, _ in intervals)
    kind = "empty interval" if empty else "Hall failure"
    stats[kind] += 1
    key = (D, r, ds)
    category = ("large " if data else "small ")+kind
    failures[category] = min(failures.get(category, key), key)
    if data and not empty:
        stats["cuts searched"] += 1
        for cut in range(D-1,-1,-1):
            shifted = interval_match(common_intervals(D,*data[1:],cut)
                                     +middle_intervals(D,r,ds,W,order,cut),D)
            if shifted is not None:
                word = lift_large(D,r,ds,data,shifted,order,cut)
                replay(D,r,orig,word+restore)
                stats["cuts rescued"] += 1
                stats["cuts beyond proved"] += proved is None
                break
        else:
            assert proved is None
            stats["cuts failed"] += 1
            failures["all cuts Hall"] = min(failures.get("all cuts Hall",key),key)
    elif empty:
        assert proved is None
    if permute and not empty and r <= 6:
        stats["permutation searched"] += 1
        for perm in permutations(order):
            if perm == order:
                continue
            if any(ds[i] == ds[j] and i > j for i, j in zip(perm, perm[1:])):
                continue
            exact = interval_match(fixed+middle_intervals(D, r, ds, W, perm), D)
            if exact is not None:
                word = (lift_large(D, r, ds, data, exact, perm) if data
                        else lift_small(D, r, ds, exact, perm))
                replay(D, r, orig, word+restore)
                stats["permutation rescued"] += 1
                break
        else:
            stats["permutation failed"] += 1


def exhaustive(D, r):
    """All reduced mixed lists, with 1 <= #short <= r, for this (D,r)."""
    for k in range(2, (9*r-1)//2+1):
        cap = 3*(D-r+k)-3
        scale = lcm(*range(D+1, cap+1))
        weights = {d: D*(scale//d) for d in range(D+1, cap+1)}
        for s in range(1, min(r, k-1)+1):
            def extend(prefix, budget):
                i = len(prefix)
                if i == k:
                    if prefix[-1] > 2*D:
                        yield tuple(prefix)
                    return
                short = i < s
                lo = max(prefix[-1] if prefix else D+1, D+1 if short else 2*D)
                hi = 2*D-1 if short else cap
                # Lower bound on the cost of the remaining suffix.
                rest = max(s-i-1, 0)*weights[2*D-1]+(k-max(i+1,s))*weights[cap]
                for d in range(lo, hi+1):
                    if weights[d]+rest <= budget:
                        yield from extend(prefix+[d], budget-weights[d])
            yield from extend([], r*scale)


def random_profiles(count, seed, mild):
    rng = Random(seed)
    for _ in range(count):
        r = rng.randint(1, 32)
        D = 7*r+rng.randrange(3*r+1)
        k = rng.randint(2, (9*r-1)//2)
        s = rng.randint(1, min(r, k-1))
        cap = 3*(D-r+k)-3
        ds = [2*D-1]*s+[cap]*(k-s)
        room = r-sum(F(D, d) for d in ds)
        if room < 0:
            continue
        A = rng.randint(1, max(1, min(r, (max(1,k-2*r)+43)//9+1))) if mild else D-1
        for i in rng.sample(range(k), k):
            available = room+F(D, ds[i])
            lo = max(2*D-A if i < s else 2*D, ceil(F(D, 1)/available))
            hi = ds[i]
            d = rng.choice((lo, hi, rng.randint(lo, hi), min(hi,lo+rng.randrange(r+1))))
            ds[i] = d
            room = available-F(D, d)
        if max(ds) > 2*D:
            yield D, r, tuple(sorted(ds))


def tight_profiles(count,seed):
    """Target nonempty, often very narrow, middle-task intervals."""
    rng = Random(seed)
    for _ in range(count):
        r = rng.randint(2,40)
        D = 7*r+rng.randrange(2*r+1)
        k = rng.randint(2*r+1,(9*r-1)//2)
        s = rng.choice((r,r,max(1,r-1),rng.randint(1,r)))
        W = 2*(k-2*r)
        cap = 3*(D-r+k)-3
        ds = [2*D-1]*s+[cap]*(k-s)
        room = r-sum(F(D,d) for d in ds)
        if room < 0:
            continue
        for i in range(s):
            available = room+F(D,ds[i])
            lo = max((3*D+W+i+2)//2,ceil(F(D,1)/available),ds[i-1] if i else D+1)
            hi = ds[i]
            d = rng.choice((lo,lo,min(hi,lo+1),rng.randint(lo,hi)))
            ds[i] = d
            room = available-F(D,d)
        for i in rng.sample(range(s,k),k-s):
            available = room+F(D,ds[i])
            lo = max(2*D,ceil(F(D,1)/available))
            hi = ds[i]
            d = rng.choice((lo,hi,rng.randint(lo,hi),min(hi,lo+rng.randrange(r+1))))
            ds[i] = d
            room = available-F(D,d)
        if max(ds)>2*D:
            yield D,r,tuple(sorted(ds))


def boundaries(limit):
    for r in range(1,limit+1):
        for D in (7*r,7*r+1,8*r):
            for k in sorted({r+1,2*r,2*r+1,2*r+max(1,r//2),3*r,(9*r-1)//2}):
                m = max(1,k-2*r)
                for s in sorted({1,max(1,r-1),r}):
                    for A in sorted({1,2,max(1,r-s),max(1,(m+43)//9),
                                     max(1,(29*m+78)//88)}):
                        d = 2*D-A
                        room = r-F(s*D,d)
                        if d <= D or room <= 0:
                            continue
                        e = max(2*D+1,ceil(F(D*(k-s),1)/room))
                        yield D,r,(d,)*s+(e,)*(k-s)


def fixed_column_witness(D, r, ds):
    """Exact, small-profile search: all fixed common columns and exception triples.

    Returns a full word on success. None excludes only this fixed-column model.
    """
    c = D-r
    k = len(ds)
    assert r <= 3 and k <= 9
    for cols in combinations(range(1, D+1), r):
        free = [D*row+x for row in range(3) for x in cols]
        free += list(range(3*D+1, 3*(c+k)+1))
        assert len(free) == 3*k
        triples = list(combinations(range(3*k), 3))
        choices = []
        for d in ds:
            choices.append([(1<<i | 1<<j | 1<<h, (i,j,h)) for i,j,h in triples
                            if free[i] <= d and free[j]-free[i] <= d
                            and free[h]-free[j] <= d])
        failed = set()
        def search(used, remaining):
            if not remaining:
                return []
            state = (used, remaining)
            if state in failed:
                return None
            pools = [(sum(not (mask & used) for mask, _ in choices[i]), i)
                     for i in remaining]
            count, i = min(pools)
            if count:
                rest = tuple(j for j in remaining if j != i)
                for mask, triple in choices[i]:
                    if mask & used:
                        continue
                    answer = search(used|mask, rest)
                    if answer is not None:
                        return [(i,triple)]+answer
            failed.add(state)
            return None
        found = search(0, tuple(range(k)))
        if found is not None:
            word = [None]*(3*(c+k))
            for i, x in enumerate(p for p in range(1,D+1) if p not in cols):
                for row in range(3):
                    word[D*row+x-1] = i
            for i, triple in found:
                for j in triple:
                    word[free[j]-1] = c+i
            replay(D,r,ds,word)
            return word
    return None


def obstruction_regressions():
    examples = [(14, 2, (18,41,48,48,48)),
                (21, 3, (35,41,41,42,72,72,72))]
    for D, r, ds in examples:
        stats, failures = Counter(), {}
        test(D,r,ds,stats,failures,permute=True)
        assert not stats["interval matched"] and not stats["permutation rescued"]
        word = fixed_column_witness(D,r,ds)
        assert word is not None, (D,r,ds)
        where = [[i for i, j in enumerate(word,1) if j == D-r+h] for h in range(len(ds))]
        print("obstruction", D,r,ds,dict(stats),"exception visits",where,flush=True)

    # Every individual sorted-tail interval is nonempty, but the
    # two shortest tasks force seconds 87,88, the next two 89,90.
    # Their firsts would have to occupy four distinct days in 43..45.
    D,r,ds = 28,4,(44,44,45,45,96,96,96,96,96)
    data = base(D,r,ds)
    W = 2*(len(ds)-2*r)
    assert all(2*d >= 3*D+W+j for j,d in enumerate(ds[:r],1))
    for order in permutations(range(r)):
        for cut in range(D+1):
            assert interval_match(common_intervals(D,*data[1:],cut)
                                  +middle_intervals(D,r,ds,W,order,cut),D) is None
    c = D-r
    row = list(range(c,c+r))+list(range(c))
    word = row*3+list(range(D,c+len(ds)))*3
    replay(D,r,ds,word)
    print("all cuts and tail orders obstruction",D,r,ds,
          "fixed-column replay passed",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive", action="store_true")
    parser.add_argument("--boundary",type=int,default=20)
    parser.add_argument("--trials", type=int, default=10000, help="attempts per random mode")
    parser.add_argument("--seed", type=int, default=8128)
    parser.add_argument("--tight-trials",type=int,default=0)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("run without -O")
    obstruction_regressions()
    stats, failures = Counter(), {}
    for D,r,ds in boundaries(args.boundary):
        test(D,r,ds,stats,failures,permute=True)
    print("boundary",args.boundary,dict(stats),"minimal failures",failures,flush=True)
    if args.exhaustive:
        for D,r in ((7,1),(8,1),(14,2),(15,2)):
            stats, failures = Counter(), {}
            for ds in exhaustive(D,r):
                test(D,r,ds,stats,failures,permute=True)
            print("exhaustive",D,r,dict(stats),"minimal failures",failures,flush=True)
    for mild in (False,True):
        stats, failures = Counter(), {}
        for D,r,ds in random_profiles(args.trials,args.seed+int(mild),mild):
            test(D,r,ds,stats,failures,permute=True)
        print("random", "mild" if mild else "wide", "attempts",args.trials,
              dict(stats),"minimal failures",failures,flush=True)
    if args.tight_trials:
        stats,failures = Counter(),{}
        for D,r,ds in tight_profiles(args.tight_trials,args.seed+2):
            test(D,r,ds,stats,failures,permute=True)
        print("tight attempts",args.tight_trials,dict(stats),"minimal failures",failures,flush=True)


if __name__ == "__main__":
    main()
