#!/usr/bin/env python3
"""Replay the bad calendars in inserting_one_task.md, without floating point."""
import argparse
from array import array
from collections import Counter
from itertools import combinations_with_replacement


# A block assignment. Each tuple describes three blocks and a count.
PATTERNS = {
    3: [(1, 1, 1, 15), (1, 4, 7, 7), (2, 5, 8, 7), (3, 6, 9, 7),
        (3, 6, 8, 45)],
    5: [(2, 7, 12, 45), (4, 9, 14, 45), (5, 10, 15, 45)],
}


def block_table():
    blocks = [[] for _ in range(15)]
    for j, patterns in PATTERNS.items():
        count = 0
        for x, y, z, c in patterns:
            assert 0 < x <= j and x <= y <= x+j and y <= z <= y+j
            for _ in range(c):
                for i in (x, y, z):
                    blocks[i-1].append((j, count))
                count += 1
        assert count == 27*j
    assert list(map(len, blocks)) == [52]*9+[45, 0, 45, 0, 45, 45]
    return blocks


def audit(word, reduced, original, D):
    """Direct wait test and a difference array of independently blocked cuts."""
    assert len(word) == 3*len(reduced) == 3*len(original)
    last = array('i', [0])*len(reduced)
    cnt = bytearray(len(reduced))
    bad = array('i', [0])*(D+1)
    forced = 0
    prefix = array('i', [0])*len(reduced)
    for v, label in enumerate(word, 1):
        assert 0 <= label < len(last)
        u = last[label]
        assert 0 < v-u <= reduced[label] <= original[label]
        cnt[label] += 1
        if D and cnt[label] == 2:
            moved = sum(j*D < v for j in range(1, 4))
            forced += v+moved > 2*original[label]
        last[label] = v
        # A later wait may also force a violation by the total
        # displacement from day zero, even if its start is movable.
        early = original[label]*cnt[label]-v
        if D and early < 3:
            prefix[label] = max(prefix[label], min(D, v-early*(D-1)))
        # For t1 in this interval even the latest possible end of the
        # first (slack+1) insertions is before v. Old waits of a label
        # are disjoint, so that label counts at most once at each cut.
        slack = original[label]-(v-u)
        if D and slack < 3:
            hi = min(D, v-slack*(D-1))
            if hi > u:
                bad[u] += 1
                bad[hi] -= 1
    assert min(cnt) == max(cnt) == 3
    if D:
        result, value = len(reduced), 0
        for i in range(D):
            value += bad[i]
            result = min(value, result)
        # Separate lower bounds, without double counting labels.
        return max(result, prefix.count(D)), forced


def direct_insertion(word, ds, D):
    """Exhaust all triples of insertion cuts and replay the merged word."""
    for cuts in combinations_with_replacement(range(len(word)+1), 3):
        if max(cuts[0], cuts[1]-cuts[0], cuts[2]-cuts[1]) >= D:
            continue
        merged = list(word)
        for i, t in enumerate(cuts):
            merged.insert(t+i, len(ds))
        last = [0]*(len(ds)+1)
        limits = ds+[D]
        for v, k in enumerate(merged, 1):
            if v-last[k] > limits[k]:
                break
            last[k] = v
        else:
            return True
    return False


def small(m):
    a = 2*m
    rows = [(1, 3, a+2)]+[(x, x+a-1, x+2*a-2) for x in range(5, a, 2)]
    rows += [(a, 2*a, 3*a), (2, a+3, 2*a+1)]
    rows += [(x, x+a+1, x+2*a) for x in range(4, a, 2)]
    rows += [(a+1, 2*a+2, 3*a-1)]
    word = [-1]*(3*a)
    for j, row in enumerate(rows):
        for t in row:
            assert word[t-1] == -1
            word[t-1] = j
    reduced = [a-1]*(m-1)+[a]+[a+1]*m
    for D in (a, a+2):
        ds = [a]*(m-(D == a))+[a+2]*(m+(D == a))
        assert audit(word, reduced, ds, D)[0] >= 1
        if m <= 6:
            assert not direct_insertion(word, ds, D)


def make_instance(M):
    # Integer upper estimates with a final two-sided check of (4).
    unit = 100000*M**3
    cost = lambda d: (unit+d-1)//d
    def levels(shift):
        for j in (3, 5):
            end = 2*j*M+shift
            for d in range(end-M//20, end):
                yield d, 20*j
    def total(shift):
        return sum(cost(d)*n for d, n in levels(shift))
    lo, hi = 0, M//20
    assert total(lo) > unit >= total(hi)
    while hi > lo+1:
        mid = (hi+lo)//2
        if total(mid) > unit:
            lo = mid
        else:
            hi = mid
    ds = array('i')
    mass = total(lo)
    for d, n in levels(lo):
        diff = cost(d)-cost(d+1)
        change = min(n, max(0, (mass-unit+diff-1)//diff))
        mass -= change*diff
        ds.extend([d+1]*change+[d]*(n-change))
    counts = Counter(ds)
    assert len(ds) == 8*M and max(counts.values()) <= 200
    assert mass == sum(cost(d)*k for d, k in counts.items()) <= unit
    assert (unit-mass+len(ds))*25*M*M <= unit
    return ds, unit


def large(b, mode, ds, unit, blocks):
    M = 5400*b
    if mode == 'original':
        D, original = 0, ds
    elif mode == 'unchanged':
        D, original = ds[-1], ds[:-1]
    else:
        D, original = ds[0], ds[1:]
    reduced = array('i', (d-(mode == 'one') for d in original))
    if D:
        # Exercise the large tightening case in both tests.
        reduced[0] -= M//4
    assert sum(((unit+d-1)//d)*n for d, n in Counter(reduced).items()) <= unit
    word = array('i', [-1])*(3*len(original))
    used = bytearray(len(original))

    def put(label, dates):
        assert not used[label]
        used[label] = 1
        for day in dates:
            assert word[day-1] == -1
            word[day-1] = label

    if D:
        first = []
        for j in sorted(range(len(original)), key=original.__getitem__):
            if mode == 'one' and original[j] < 9*M:
                continue
            if original[j]-reduced[j] != (mode == 'one'):
                continue
            if not first or original[j] >= original[first[-1]]+2:
                first.append(j)
            if len(first) == b:
                break
        assert len(first) == b
        for j in first:
            d = reduced[j]
            put(j, (d, 2*d, 2*d+1))
    pos = 1
    other = {3: array('i'), 5: array('i')}
    for j, d in enumerate(original):
        if d-reduced[j] > M//20:
            put(j, range(pos, pos+3))
            pos += 3
        if not used[j]:
            other[3 if d < 7*M else 5].append(j)
    pos = 0
    for block in blocks:
        for repeat in range(M//27):
            for j, base in block:
                k = repeat*27*j+base
                if k < len(other[j]):
                    while word[pos] != -1:
                        pos += 1
                    word[pos] = other[j][k]
                    pos += 1
    bound = audit(word, reduced, original, D)
    if D:
        assert min(bound) >= b
        print(mode, 'D', D, 'lower bounds on blocked labels and forced middle changes', bound)
    else:
        print(mode, 'tasks', len(original), 'days', len(word))


def main():
    if not __debug__:
        raise RuntimeError('Verification requires Python assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=60)
    parser.add_argument('--b', type=int, default=0,
                        help='also construct 43200*b tasks (b >= 10)')
    args = parser.parse_args()
    assert args.limit >= 2 and (not args.b or args.b >= 10)
    blocks = block_table()
    for m in range(2, args.limit+1):
        small(m)
    print('block table and', 2*(args.limit-1), 'two-class tests passed', flush=True)
    if args.b:
        ds, unit = make_instance(5400*args.b)
        for mode in ('original', 'unchanged', 'one'):
            large(args.b, mode, ds, unit, blocks)


if __name__ == '__main__':
    main()
