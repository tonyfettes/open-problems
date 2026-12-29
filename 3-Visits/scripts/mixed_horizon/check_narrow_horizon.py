#!/usr/bin/env python3
"""Exact compressed calendar tests for narrow_horizon.md.

The test profiles have a large constant-deadline population. A positive
integer in a word denotes that many consecutive *different* members of
this population, assigned cyclically. Named tasks are individual objects.
All arithmetic, including the cut positions, is integral or rational.
"""
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import chain, count
from math import ceil
from random import Random

SMALL = F(1, 1000)
TINY = F(1, 10**9)
DELTA = F(1, 4 * 10**6)
DECAY = F(499999, 10**6)


@dataclass(frozen=True, order=True)
class Task:
    d: int
    need: int
    index: int


def size(word):
    return sum(a if isinstance(a, int) else 1 for a in word)


def cut(word, length):
    """Split before the position with zero-based rank length."""
    assert length >= 0
    for i, a in enumerate(word):
        n = a if isinstance(a, int) else 1
        if not length:
            return word[:i], word[i:]
        if length < n:
            return word[:i]+[length], [n-length]+word[i+1:]
        length -= n
    assert length == 0
    return word[:], []


def insert(word, moves):
    out = []
    prev = 0
    for at, block in sorted(moves, key=lambda m: m[0]):
        head, word = cut(word, at-prev)
        out.extend(head)
        out.extend(block)
        prev = at
    return out + word


def audit(profile, word):
    """Verify actual dates without using the construction's cuts or rank bounds."""
    bulk, d, tasks = profile
    assert bulk > 0
    dates = defaultdict(list)
    runs = [[], [], []]
    day = nb = 0
    for a in word:
        if isinstance(a, Task):
            day += 1
            dates[a].append(day)
        else:
            assert isinstance(a, int) and a > 0
            while a:
                j, rank = divmod(nb, bulk)
                take = min(a, bulk-rank)
                # Dates for this half-open rank interval are rank + offset.
                runs[j].append((rank, rank+take, day+1-rank))
                a -= take
                day += take
                nb += take
    assert nb == 3*bulk and set(dates) == set(tasks)
    for a, row in dates.items():
        assert a.need <= len(row) <= 3
        assert all(0 < y-x <= a.d for x, y in zip([0]+row, row)), (a, row)
    assert all(end-1+offset <= d for _, end, offset in runs[0])
    for earlier, later in zip(runs, runs[1:]):
        i = j = checked = 0
        while i < len(earlier) and j < len(later):
            s, t, u = earlier[i]
            x, y, z = later[j]
            assert max(s, x) < min(t, y) and 1 <= z-u <= d, (u, z, d)
            checked += min(t, y) - max(s, x)
            i += t <= y
            j += y <= t
        assert checked == bulk
    return day


def verify_input(profile):
    """Compute the last violating rank directly, coalescing equal bounds."""
    bulk, d, tasks = profile
    freq = Counter(a.d for a in tasks)
    freq[d] += bulk
    if sum(F(n, limit) for limit, n in freq.items()) > 1:
        return None
    bounds = Counter()
    for limit, n in freq.items():
        for p in (limit, (3*limit+1)//2, 2*limit+1):
            bounds[p] += n
    rank = t = 0
    for p, n in sorted(bounds.items()):
        rank += n
        if p < rank:
            t = rank
    w = min(freq)
    assert 0 < (t-3*w)*10**22 <= w
    assert 2*d+1 < t
    for a in tasks:
        assert a.need == (a.d < t) + (3*a.d <= 2*t-2) + (2*a.d <= t-2)
    return w, t


def permutations(labels, allowed):
    """Cumulative insertion, with compressed capacity intervals."""
    def bound(a):
        return allowed(None if isinstance(a, int) else a)

    labels = sorted(labels, key=bound)
    short = [a for a in labels if bound(a) < 0]
    assert all(isinstance(a, Task) for a in short)
    if not short:
        return [labels]*3
    cols = labels[len(short):][::-1]
    q = -bound(short[0])
    prefix, _ = cut(cols, 2*q-1)
    target = sum(bound(a)*size([a]) for a in prefix)-q+1
    ends = []
    for a in short:
        target -= bound(a)
        rank, balance = 0, target
        for b in cols:
            value = bound(b)
            if value*size([b]) >= balance:
                rank += (balance+value-1)//value
                break
            rank += size([b])
            balance -= value*size([b])
        else:
            raise AssertionError("insufficient capacity")
        assert rank >= 2*q
        ends.append((rank, a))
    return [insert(cols, [(r+j*bound(a), [a]) for r, a in ends]) for j in range(3)]


def split(labels, allowed, left):
    """The exact-size split in the note, counting ranks by runs."""
    def bound(a):
        return allowed(None if isinstance(a, int) else a)

    p = n = 0
    total = size(labels)
    parts = [], []
    for a in sorted(labels, key=bound):
        p += size([a])
        taken = p*left//total-n
        x, y = cut([a], taken)
        parts[0].extend(x)
        parts[1].extend(y)
        n += taken
    assert n == left
    return parts


def alpha(a, w):
    return max(F(0), 2-F(a.d, w))


def paths(pairs, w):
    small = all(alpha(a, w) < SMALL for a in pairs)
    theta = SMALL if small else TINY
    length = sum(alpha(a, w) >= theta for a in pairs)
    length += (len(pairs)-length) % 2
    head = pairs[:length]
    charge = sum((alpha(a, w)/(2-alpha(a, w)) for a in head), F(0))
    for g in range(length % 2, length+1, 2):
        chains = {a: [] for a in head[:g]}
        i = g
        for a in chains:
            load = alpha(a, w)
            while i < length:
                y, x = head[i:i+2]
                cost = alpha(x if chains[a] else y, w)
                if load + cost > 1-DELTA:
                    break
                chains[a].append((y, x))
                load += cost
                i += 2
        if i == length:
            assert charge >= F(49, 100)*(g-2)
            return theta, charge, chains, pairs[length:]
    raise AssertionError("packing failed")


def path_slots(chains, w, h, e, moved, phase, k, lower, stats):
    """Return the actual keys, all three cuts of each step, and its tail."""
    keys, slots, tail = {}, [[], [], []], []
    xi = F(10**5*e, h)
    for guard, steps in chains.items():
        b = phase if guard in moved else F(0)
        assert b + sum(alpha(x, w) for _, x in steps) <= 1-alpha(guard, w)-DELTA/2
        prev = b
        keys[guard] = steps[0][1] if steps else guard
        for i, (y, x) in enumerate(steps):
            t = max(prev + alpha(x, w), alpha(y, w)) + xi
            assert t <= 1-alpha(guard, w)-DELTA/3
            nxt = guard if i+1 == len(steps) else steps[i+1][1]
            at = int(h*t)
            if lower and abs(2*h*t-h) <= 4000*e:
                at += 4000*e
                stats["middle clearance"] += 1
            for row, a in enumerate((x, y, nxt)):
                slots[row].append((at+row*max(2, 4*k), [a]))
            tail.append(y)
            prev = t
            stats["steps"] += 1
        if steps and guard in moved:
            stats["moved path"] += 1
    return keys, slots, tail


def partners(pool):
    assert len(pool) % 2 == 0
    return dict(zip(pool[1::2], pool[::2]))


def allowance(mates, h, d, k, cap, bonus=0):
    def allowed(a):
        if a is None:
            x = d-h
        elif a in mates:
            x = (a.d-2*h)//2
        else:
            x = a.d-h
        return min(cap, x) + k + bonus

    return allowed


def assemble(profile, w, total, stats):
    bulk, d, tasks = profile
    e = total-3*w
    normal = sorted(a for a in tasks if a.need == 3 and a.d < w+100*e)
    other = sorted(a for a in tasks if a.need == 3 and a not in normal)
    singles = sorted(a for a in tasks if a.need == 1)
    pairs = sorted(a for a in tasks if a.need == 2)
    near = other + [a for a in pairs if a.d*10**6 <= 1500001*w]
    head = [a for a in pairs if a not in near]
    theta, charge, chains, pool = paths(head, w)
    p = sum(map(len, chains.values()))
    c, m = len(singles), len(normal)+bulk
    q, v = len(near)+len(chains), len(pool)//2
    main = 3*(m+p+v)+2*q+c
    r = -main % 3
    h = (main+r)//3
    assert main + p+v+len(other) == total
    assert w-4*e <= h <= w+e
    stats["residue "+str(r)] += 1
    k = source = 0
    for t in range(1, 5*e):
        tests = (sum(a.d >= h+2*t for a in normal) + bulk*(d >= h+2*t) >= 3*t,
                 sum(2*a.d >= 3*h+4*t for a in near) >= 9*t,
                 sum(a.d >= 3*h for a in singles) >= 9*t,
                 sum(a.d >= 2*h+4*t for a in pool) >= 6*t)
        if not any(tests):
            break
        k, source = t, 1+tests.index(True)
    cap = 2*k+1
    if k == 0 and len(normal) >= 3-r and all(
            a.d >= h-1+i for i, a in enumerate(normal[-(3-r):], 1)):
        k, source = 1, 1
        stats["weak endpoint"] += 1
    if not k and r == 1 and p+v:
        if p:
            steps = next(s for s in chains.values() if s)
            y, x = steps.pop(0)
            stats["break step"] += 1
        else:
            y, x = pool[:2]
            pool = pool[2:]
            stats["break virtual"] += 1
        chains[y], chains[x] = [], []
        q += 2
        r = 0
    if not k and r == 1:
        assert not pool and not p
        stats["single chain"] += 1
        return one_left(bulk, d, normal, near+list(chains), singles, other, h, stats)
    assert k or r == 0
    if not k and d == h and ((not q and not c and pool) or
                  (q == c == len(chains) == 1 and theta == SMALL and
                   100*singles[0].d <= 202*h)):
        stats["double"] += 1
        return double(bulk, d, normal, sorted(pool+list(chains)+singles), h, stats)

    z, width = 3*k-r, h-k
    low, end = [[], [], []], [[], [], []]
    if k:
        stats["source "+str(source)] += 1
        if source == 1:
            end, normal = [normal[-z:]]*3, normal[:-z]
        elif source == 2:
            a, b, f = near[-3*z:-2*z], near[-2*z:-z], near[-z:]
            low, end, near = [a, f, b], [b, a, f], near[:-3*z]
        elif source == 3:
            end = [singles[-3*z:-2*z], singles[-2*z:-z], singles[-z:]]
            singles = singles[:-3*z]
        else:
            selected = partners(pool[-2*z:])
            end, pool = [list(selected), list(selected.values()), list(selected)], pool[:-2*z]

    mates = partners(pool)
    allowed = allowance(mates, h, d, k, cap)
    budget = sum(map(allowed, normal+list(mates))) + bulk*allowed(None)
    small = theta == SMALL
    bonus = k == 0 and budget < (F(5, 1000) if small else F(1, 10**5))*h
    g = ceil(F(11, 10)*theta*h)
    num = 0
    if bonus:
        spare = F(len(chains), 6)-DECAY*charge
        if q == c == len(chains) == 1:
            spare -= max(0, F(h, singles[0].d)-F(1, 3))
        num = ceil((spare + (F(12, 1000) if small else F(1, 10**4)))*h)
        stats["bonus"] += 1
    elif k == 0:
        stats["plain"] += 1
    boundary = list(chains)+near
    moves = [[], [], []]
    special = bonus and (q, c) in ((1, 1), (0, 3))
    if special:
        stats["short boundary"] += 1
        a = normal.pop()
        opening = [a, a]
        before = [opening, [a], []]
        combined = boundary + singles
        moves[1] = combined[:1]
        moves[2] = boundary+combined[1:]
    else:
        i = len(boundary)
        take = min(i+z, len(singles))
        s = (i+z-take)//3
        l = (len(singles)-take)//3
        assert i+z == take+3*s and len(singles) == take+3*l
        opening = [a for a in normal[:s] for _ in range(3)]+singles[:take+l]
        normal = normal[s:]
        before = [opening, singles[take+l:take+2*l]+boundary, singles[take+2*l:]+boundary]
        if bonus:
            def slack(a):
                if a in chains:
                    return 1-alpha(a, w)-sum(alpha(x, w) for _, x in chains[a])
                return -1 if a.need > 1 else -2

            moves[2] = sorted(before[2][::-1], key=slack, reverse=True)[:2]
            moves[1] = [moves[2][0]] if q else before[1][-1:]
            for j in (1, 2):
                before[j] = [a for a in before[j] if a not in moves[j]]
    assert len(moves[1]) == int(bonus) and len(moves[2]) == 2*int(bonus)
    keys, slots, extra = path_slots(chains, w, h, e, moves[2], F(g+num, h),
                                    k, bool(low[0]), stats)
    before[2] = [keys.get(a, a) for a in before[2]]
    moves[2] = [keys.get(a, a) for a in moves[2]]
    free = normal + list(mates) + [bulk-2*g]
    left = 0
    if low[0]:
        left = h//2 - size(opening) - g - sum(2*r < h for r, _ in slots[0])
        a, b = split(free, allowed, left)
        rows = [x+y for x, y in zip(permutations(a, allowed), permutations(b, allowed))]
    elif bonus:
        # In these fixtures only O(e) named labels have negative allowances.
        # The remaining prefix is drawn from the bulk. No swaps are needed.
        a = [x for x in free if isinstance(x, Task) and allowed(x) < 0]
        b = [x for x in free if isinstance(x, Task) and allowed(x) >= 0]
        b.append(bulk-2*g-num+len(a))
        a.append(num-len(a))
        plus = allowance(mates, h, d, k, cap, 1)
        rows = [x+y for x, y in zip(permutations(a, plus), permutations(b, allowed))]
    else:
        rows = permutations(free, allowed)
    word = []
    for j in range(3):
        if low[j]:
            slots[j].append((g+left, low[j]))
        if moves[j]:
            slots[j].append((g+num, moves[j]))
        active = [g]+rows[j]+[g]
        if j == 1:
            active = [mates.get(x, x) for x in active]
        word += before[j]+insert(active, slots[j])+end[j]
        assert size(word) == (j+1)*width+z
    return word + other + list(mates.values()) + extra + (end[1] if source == 4 else [])


def one_left(bulk, d, normal, boundary, singles, other, h, stats):
    assert d == h
    boundary.sort()
    if boundary:
        x = y = boundary.pop()
    else:
        x, y = singles[-2:]
        singles = singles[:-2]
        stats["two singles"] += 1
    q, c = len(boundary), len(singles)
    s, l = max(0, q-c)//3, max(0, c-q)//3
    first = [a for a in normal[:s] for _ in range(3)] + singles[:min(q, c)]
    normal = normal[s:]
    deficits = [a for a in normal if a.d < h]
    exact = normal[len(deficits):]
    assert deficits and q == 3*s+min(q, c) and c == 3*l+min(q, c)
    pos = [0]
    for a in deficits:
        pos.append(pos[-1] + h-a.d - 1)
    word = []
    for j, packet in enumerate(([deficits[0]]+deficits, deficits+[x],
                                deficits[1:]+[y, y])):
        row = insert([bulk]+exact, [(n, [a]) for n, a in zip(pos, packet, strict=True)])
        block = singles[min(q, c)+l*j:min(q, c)+l*(j+1)]
        if 100*x.d < 115*h:
            stats["delayed singles"] += int(j == 0 and l > 0)
            row = insert(row, [(pos[-1]+len(packet), block)])
            block = []
        word += block+(first if j == 0 else boundary)+row
    # Delete surplus copies of the chain terminus.
    word.pop(len(word)-1-word[::-1].index(y))
    return word+other


def double(bulk, d, normal, slow, h, stats):
    assert d == h and slow
    if normal[-1].d <= h and len(slow) == 2:
        stats["two slow"] += 1
        a = normal.pop()
        deficits = [b for b in normal if b.d < h]
        exact = normal[len(deficits):]
        part = [[], [], []]
        for b in deficits:
            u = h-b.d-1
            t = [u] if u else []
            part[0] += t+t+[b]
            part[1] += t+[b]+t
            part[2] += [b]+t+t
        length = size(part[0])
        rows = [p+[bulk-length+len(deficits)]+exact for p in part]
        rows[1] = insert(rows[1], [(h//2, slow[:1])])
        rows[2] = insert(rows[2], [(length, slow[1:])])
        return [a, a]+rows[0]+[a]+rows[1]+rows[2]+slow

    use_r = normal[-1].d > h
    stats["R suffix" if use_r else "two X suffix"] += 1
    opening = [normal.pop(0)]*3
    if use_r:
        r = normal.pop()
        x, y = slow[:2]
        suffix = [[r, x], [y, r], [x, r]]
        extra = [y]
        slow = slow[2:]
    else:
        x1, x2, y, high = slow[:3]+slow[-1:]
        suffix = [[x1, x2], [y, high], [x1, x2]]
        extra = [high, y]
        slow = slow[3:-1]
    g, shift = ceil(F(h, 100)), ceil(F(h, 200))
    mates = partners(slow)
    free = normal + list(mates) + [bulk-2*g+2]
    rows = permutations(free, allowance(mates, h, d, 1, 1))
    word = opening
    for j, row in enumerate(rows):
        middle = [mates.get(a, a) if j == 1 else a for a in row]
        left = g-2 if j == 0 else g-shift-1
        right = g-2 if j < 2 or use_r else left
        word += [g]+middle+insert([g-2], [(left, suffix[j][:1]), (right, suffix[j][1:])])
    return word+list(mates.values())+extra


def fixture(name, *, far=(), virtual=(), medium=0, triple=(), single=(),
            high=(), bulk_offset=0, gaps=(20, 12, 6), h=10**26):
    """Design the small groups first, then solve (5) for the ordinary count."""
    w = h-max(gaps)
    ids = count()

    def tasks(ds, need):
        return [Task(d, need, next(ids)) for d in ds]

    def value(x):
        # Rational multiples and integer offsets from twice the width.
        return 2*h+x if isinstance(x, int) else int(x*h)

    pairs = tasks([3*h//2+1000]*medium+list(map(value, list(far)+list(virtual))), 2)
    long_triples = tasks(map(value, triple), 3)
    singles = tasks(map(value, single), 1)
    large = sorted(a for a in pairs if a.d*10**6 > 1500001*w)
    _, _, chains, pool = paths(large, w)
    u = sum(map(len, chains.values()))+len(pool)//2
    q = len(chains)+medium+len(triple)
    m = h-u-(2*q+len(singles)+2)//3
    normal = tasks([h-i for i in gaps]+[h+i for i in high]+[h+bulk_offset]*100, 3)
    return name, (m-len(normal), h+bulk_offset, normal+long_triples+pairs+singles)


def fixtures():
    a, b, c = F(179, 100), F(191, 100), F(199, 100)
    y = F(19999, 10000)
    n = F(14999, 10000)
    s = F(29999, 10000)
    yield fixture("ordinary source", far=[a, b, c]*6, high=[4]*6, bulk_offset=1)
    yield fixture("medium source", medium=9, far=[a, b, c]*5, bulk_offset=1)
    yield fixture("single source", single=[F(3)]*9, far=[b]*9, bulk_offset=1)
    yield fixture("virtual source", virtual=[4]*16, far=[b]*11, bulk_offset=1)
    yield fixture("weak endpoint", medium=2, triple=[n]*2, high=[2, 1])
    yield fixture("plain", bulk_offset=1, far=[a]*4, single=[s])
    yield fixture("no other groups", bulk_offset=1)
    yield fixture("two keys", far=[b]*14, virtual=[F(2)-TINY/2]*4, single=[s]*2)
    yield fixture("two different steps", far=[a, a, b, b, c, c], single=[s]*2)
    yield fixture("only singles", single=[10**26-1]*3, high=[1]*50)
    yield fixture("six singles", single=[10**26-1]*6, high=[1]*50)
    yield fixture("medium dates", medium=4, single=[10**26-1]*4)
    yield fixture("three near", medium=3)
    yield fixture("one key", far=[c]*3, single=[F(21, 10)])
    yield fixture("one key, late single", far=[c]*3, single=[s]*4)
    yield fixture("one small guard", virtual=[y]*3, single=[s])
    yield fixture("triple boundary", triple=[F(3, 2)-F(100, 10**26)], single=[10**26-1], high=[1]*100)
    yield fixture("split path", far=[b]*7)
    yield fixture("split virtual", medium=1, virtual=[y]*4)
    yield fixture("one left", medium=1)
    yield fixture("one left with singles", triple=[F(11, 10)], single=[s]*3)
    yield fixture("two guards", far=[a, b], single=[s]*2)
    yield fixture("two singles", single=[s]*2)
    yield fixture("R suffix", virtual=[-50]*4, high=[1]*150)
    yield fixture("two X suffix", virtual=[3]*80)
    yield fixture("two-slow final", virtual=[-100], single=[F(201, 100)])
    yield fixture("moving virtual", medium=9, virtual=[y]*40, bulk_offset=1)
    yield fixture("overlap occupied phases", far=[F(151, 100)]*12,
                  medium=9, bulk_offset=1)
    yield fixture("middle clearance", far=[F(7, 4)+F(6100000, 10**26)]*5, medium=9, bulk_offset=1)


def generated(rng, i):
    h = 10**26+rng.randint(0, 100000)
    # Keep the small groups discrete to create many coincident slots.
    density = rng.randint(0, 4)
    far = [rng.choice((F(151, 100), F(7, 4), F(19, 10), F(199, 100),
                       F(2)-F(2, 10**9))) for _ in range(rng.randrange(16))]
    virtual = [rng.choice((F(2)-TINY/3, -300, 3, 4)) for _ in range(rng.choice((0, 0, 20, 22, 25)))]
    medium = rng.choice((0, 1, 2, 3, 9, 18))
    triple = [F(rng.randint(1300, 1499), 1000) for _ in range(rng.randrange(4))]
    single = [F(rng.randint(2350, 2999), 1000) for _ in range(rng.randrange(7))]
    high = [rng.randint(1, 4) for _ in range(density)]
    return fixture(i, far=far, virtual=virtual, medium=medium, single=single,
                   triple=triple, high=high, bulk_offset=rng.randrange(2), h=h)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=50)
    args = parser.parse_args()
    assert __debug__ and args.trials >= 0
    stats = Counter()
    rng = Random(777013)
    accepted = fixed = 0
    for label, profile in chain(fixtures(), (generated(rng, i) for i in range(args.trials))):
        try:
            limits = verify_input(profile)
            if not limits:
                assert isinstance(label, int), "fixed fixture is above density one"
                continue
            word = assemble(profile, *limits, stats)
            assert audit(profile, word) >= limits[1]
        except Exception:
            print("failed profile", label)
            raise
        if isinstance(label, int):
            accepted += 1
        else:
            fixed += 1
    print(f"{fixed} named compressed calendars, {accepted}/{args.trials} random profiles eligible")
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
