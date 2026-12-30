#!/usr/bin/env python3
"""Replay monotone calendar repair and check the ordered-slot lemma separately."""
from collections import Counter
from fractions import Fraction
from itertools import accumulate, combinations, product
from random import Random


def need(row):
    x, y, z = sorted(row)
    return max(x, y-x, z-y)


class Calendar:
    def __init__(self, a, m, rows, stats, ds=None):
        self.a, self.m = a, m
        self.n = n = len(rows)
        self.b = n-m
        self.D = n+2*m-1  # C of the note, also the common deadline in solve()
        self.low = range(m)
        self.high = range(m, n)
        self.ds = [a]*m + [self.D]*self.b if ds is None else ds
        self.rows = [set(row) for row in rows]
        self.h, = set(range(1, 3*n+1)).difference(*self.rows)
        self.x, = [i for i, row in enumerate(rows) if len(row) == 2]
        self.stats = stats
        self.trace = []
        self.check()

    def check(self):
        used = set() if self.h is None else {self.h}
        for j, row in enumerate(self.rows):
            assert used.isdisjoint(row)
            used.update(row)
            if self.x == j:
                assert len(row) == 2
                assert any(need(row | {v}) <= self.ds[j]
                           for v in range(1, 3*self.n+1) if v not in row)
            else:
                assert len(row) == 3 and need(row) <= self.ds[j]
        assert used == set(range(1, 3*self.n+1))

    def owner(self, v):
        if v == self.h:
            return None
        return next(i for i, row in enumerate(self.rows) if v in row)

    def record(self, *step):
        self.stats[step[0]] += 1
        self.trace.append(step)
        self.check()

    def exchange(self, u, v):
        if u == v:
            return
        if u == self.h:
            u, v = v, u
        i, j = self.owner(u), self.owner(v)
        assert i != j and i != self.x and (j is None or j != self.x)
        self.rows[i] ^= {u, v}
        if j is None:
            self.h = u
            self.record('hole', u, v)
        else:
            self.rows[j] ^= {u, v}
            self.record('swap', u, v)

    def take(self, u):
        i, j = self.x, self.owner(u)
        assert i != j
        if j is None:
            self.h = None
            step = 'finish'
        else:
            assert self.ds[j] >= self.ds[i]
            self.rows[j].remove(u)
            step = 'raise' if self.ds[j] > self.ds[i] else 'equal'
        self.rows[i].add(u)
        self.x = j
        self.record(step, u)

    def fits(self, u):
        return u not in self.rows[self.x] and need(self.rows[self.x] | {u}) <= self.ds[self.x]

    def placements(self, desired, hole=None):
        # A dummy job of threshold zero holds an unused early slot.
        D = self.D
        current = {i: next((t for t in self.rows[i] if t <= D), None) for i in self.high}
        if hole is not None:
            current[-1], desired[-1] = self.h, hole
        assert set(current.values()) == set(desired.values())
        for i in sorted(self.high, key=lambda j: min(self.rows[j] - set(range(1, D+1))), reverse=True):
            u, v = current[i], desired[i]
            if u == v:
                continue
            j = next(j for j in current if current[j] == v)
            if u is None or v is None:
                self.take(u if v is None else v)
            else:
                self.exchange(u, v)
            current[i], current[j] = v, u
        assert current == desired

    def ordered(self):
        return sorted(self.high, key=lambda j: min(t for t in self.rows[j] if t > self.D))

    def canonical(self):
        D = self.D
        if self.h > D:
            self.exchange(3*self.n, self.h)
        # Untangle the last visits. Then move each third/second inversion apart.
        while True:
            order = self.ordered()
            for i, j in zip(order, order[1:]):
                if max(self.rows[i]) > max(self.rows[j]):
                    self.exchange(max(self.rows[i]), max(self.rows[j]))
                    break
            else:
                break
        while True:
            tail = sorted(t for i in order for t in self.rows[i] if t > D)
            lasts = {max(self.rows[i]) for i in order}
            for u, v in zip(tail, tail[1:]):
                if u in lasts and v not in lasts:
                    self.exchange(u, v)
                    break
            else:
                break
        return order

    def prefix(self):
        # Keep the deficient pair fixed and remove late visits of full short tasks.
        D = self.D
        while True:
            h = self.h
            if self.fits(h):
                self.take(h)
                return
            if h <= D:
                late = [max(self.rows[i]) for i in self.low if i != self.x and max(self.rows[i]) > D]
                if not late:
                    return
                self.stats['short pull'] += 1
                self.exchange(max(late), h)
                continue
            if max(max(self.rows[i]) for i in self.low) <= D:
                return
            p = h-D
            repeated = [max(w) for i in self.high
                        if len(w := [v for v in self.rows[i] if p <= v < h]) >= 2]
            if repeated:
                self.exchange(max(repeated), h)
                continue
            assert all(sum(p <= t < h for t in self.rows[i]) == 1 for i in self.high)
            late = [max(self.rows[i]) for i in self.low if i != self.x and max(self.rows[i]) > D]
            if late:
                self.stats['predecessor'] += 1
                t = max(late)
                for k in range(t-D, p):
                    q = min(v for v in self.rows[self.owner(k)] if v > k)
                    if q < t:
                        self.exchange(q, t)
                        break
                else:
                    raise AssertionError
            elif self.m > 1:
                self.stats['pin one'] += 1
                self.exchange(1, max(self.rows[next(i for i in self.low if i != self.x)]))
            else:
                self.stats['one blocked'] += 1
                self.blocked()
                return

    def blocked(self):
        D = self.D
        a = self.a
        x, y = sorted(self.rows[0])
        j = y-D
        assert self.h == D+x and 1 <= j < x
        Q, = [i for i in self.high if sorted(self.rows[i])[1] <= D]
        i = max(self.rows[Q])-D
        assert 1 <= i <= D and i not in (x, j)
        w = i
        # Rematch the first x-1 days. A second early place of Q has no lower bound.
        for r in self.high:
            if r != Q and min(self.rows[r]) < x:
                f, t, _ = sorted(self.rows[r])
                self.exchange(f, t-D)
        assert self.rows[Q] == {j, w, D+w}
        if x > a:
            self.stats['blocked late'] += 1
            self.take(j)
            self.take(self.h)
            return
        u = y-a
        assert x < u < D
        idx = {min(self.rows[i]): i for i in self.high if i != Q}
        assert set(idx) == set(range(1,D+1)) - {j, w, x}
        assert all(D+k in self.rows[i] for k, i in idx.items())
        # Assign the last block in order of the specified upper bounds.
        caps = {k:k for k in idx}
        caps[D if w == u else u] = j
        if w < u:
            caps[D] = w
        targets = {k:2*D+p for p,k in enumerate(sorted(idx, key=caps.get), 1)}
        for k in sorted(idx):
            self.exchange(max(self.rows[idx[k]]), targets[k])
        if w == u:
            self.stats['blocked coincide'] += 1
            self.exchange(2*D, self.h)
            self.exchange(u, D)
            self.exchange(D+u, self.h)
            self.exchange(D+x, self.h)
            w = D
        self.exchange(D+u, self.h)
        self.take(u)
        self.exchange(x, j)
        self.take(x)
        if w < u:
            self.stats['blocked earlier'] += 1
            self.take(max(self.rows[idx[D]]))
        else:
            self.stats['blocked later'] += 1
        self.take(self.h)

    def free_donor(self, pinned=None):
        # The current long tails are canonical. Free an extension in the
        # prefix, using a spare first visit as a movable vacancy if necessary.
        D = self.D
        active = [i for i in self.low if i not in (self.x, pinned)]
        slots = [t for t in range(1, D+1) if self.owner(t) != self.x
                 and (pinned is None or self.owner(t) != pinned)]
        candidates = [t for t in slots if self.fits(t)]
        u = candidates[0]
        order = self.ordered()

        def assign(old, new):
            early = {min(self.rows[i]) for i in order}
            # old is currently the first visit of a long row. It will be
            # replaced by new. Rematch BEFORE the exchange.
            bound = min(old, new)
            target = sorted((early-{old}) | {bound})
            target[target.index(bound)] = old
            self.placements(dict(zip(order, target)), self.h if pinned is not None else None)

        def move(t, vacancy):
            if vacancy != self.h:
                assign(vacancy, t)
            self.exchange(t, vacancy)

        if all(self.owner(t) in active for t in candidates):
            self.stats['prefix sweep'] += 1
            k = len(active)
            while True:
                free = next(v for v in slots if self.owner(v) not in active)
                last = max(max(self.rows[i]) for i in active)
                if free > last:
                    break
                move(last, free)
            if u < free:
                board = slots[:3*k+1]
                j = 3*k

                def slide(v):
                    nonlocal j
                    move(board[v], board[j])
                    j = v

                def left(floor):
                    seen = {}
                    for z in range(j-1, max(floor, j-k-2), -1):
                        i = self.owner(board[z])
                        if i in seen:
                            slide(seen[i])
                            return
                        seen[i] = z
                    raise AssertionError

                while j:
                    if j <= k:
                        slide(j-1)
                    else:
                        left(-1)
                for t in range(1, board.index(u)+1):
                    i = self.owner(board[t])
                    if need(self.rows[i] ^ {board[t], board[j]}) > self.a:
                        slide(board.index(max(self.rows[i])))
                        while j > t+k:
                            left(t)
                    slide(t)
        v = next(t for t in candidates if self.owner(t) not in active)
        if pinned is not None:
            if v != self.h:
                early = sorted({min(self.rows[i]) for i in order} - {v} | {self.h})
                self.placements(dict(zip(order, early)), hole=v)
        self.take(v)

    def late_pair(self):
        # Only the second date of X lies beyond D.
        D = self.D
        x, y = sorted(self.rows[self.x])
        available = [v for v in range(1, D+1) if self.owner(v) in self.high and self.fits(v)]
        assert self.h <= D < y
        if x > self.a and available:
            self.exchange(available[0], self.h)
            self.take(self.h)
            return
        if self.m > 1:
            if self.owner(1) not in self.low:
                self.exchange(1, self.h)
                self.exchange(max(self.rows[next(i for i in self.low if i != self.x)]), self.h)
            if self.fits(self.h):
                self.take(self.h)
                return
            self.canonical()
            self.free_donor(self.owner(1))
        else:
            p, u = min(x-1, y-D), y-self.a
            order = self.canonical()
            target = sorted(set(range(1, D+1)) - {p, u})
            i = order[target.index(x)]
            desired = dict(zip(order, target))
            desired[i] = u
            self.placements(desired, hole=p)
            self.take(u)
            self.exchange(x, p)
            self.take(x)

    def short_exchange(self, u, v):
        # Reassign longer first visits by swaps/equal transfers before moving a short day.
        i = self.owner(v)
        if i in self.high:
            order = self.ordered()
            dates = sorted({min(self.rows[j]) for j in self.high if j != self.x} - {v} | {min(u, v)})
            dates[dates.index(min(u, v))] = v
            self.placements(dict(zip(order, dates + [None])))
        self.exchange(u, v)

    def sweep(self, group, day):
        # Only the largest deadline has to cover s[b+1] from the origin.
        group = set(group)
        if day == self.h:
            return
        b = len(group)
        slots = [0] + sorted({self.h}.union(*(self.rows[i] for i in group)))
        assert len(slots) == 3*b+2
        assert all(slots[j+1] <= d for j,d in enumerate(sorted(self.ds[i] for i in group), 1))
        assert max(slots[j+b+1]-slots[j] for j in range(1, 2*b+1)) <= min(self.ds[i] for i in group)
        j = slots.index(self.h)

        def slide(v):
            nonlocal j
            self.exchange(slots[v], slots[j])
            j = v

        def back(floor):
            seen = {}
            for z in range(j-1, max(floor, j-b-2), -1):
                i = self.owner(slots[z])
                if i in seen:
                    slide(seen[i])
                    return
                seen[i] = z
            if floor == 0 and j <= b+1:
                i = max(seen, key=lambda k: self.ds[k])
                if slots[j] > min(self.ds[k] for k in group):
                    self.stats['large first'] += 1
                slide(seen[i] if slots[j] > min(self.ds[k] for k in group) else j-1)
                return
            raise AssertionError

        while j > 1:
            back(0)
        for t in range(2, slots.index(day)+1):
            i = self.owner(slots[t])
            if need(self.rows[i] ^ {slots[t], slots[j]}) > self.ds[i]:
                slide(slots.index(max(self.rows[i])))
                while j > t+b:
                    back(t)
            slide(t)
        assert self.h == day

    def mixed(self):
        assert self.m >= 2 or 1 in self.rows[self.x]
        assert min(self.ds[i] for i in self.high) >= self.D
        assert max(self.ds[i] for i in self.high) > self.D
        # Get day one into the short class without taking from a long row.
        while self.owner(1) not in self.low:
            if self.fits(self.h):
                self.take(self.h)
                return
            first = next(i for i in self.low if i != self.x)
            t = max(self.rows[first])
            if t <= self.D:
                self.exchange(t, 1)
                break
            h = self.h
            if h <= self.D:
                self.exchange(t, h)
                continue
            p = h-self.D
            repeated = [max(w) for i in self.high
                        if len(w := [v for v in self.rows[i] if p <= v < h]) >= 2]
            if repeated:
                self.exchange(max(repeated), h)
                continue
            self.stats['mixed predecessor'] += 1
            for k in range(t-self.D, p):
                q = min(v for v in self.rows[self.owner(k)] if v > k)
                if q < t:
                    self.exchange(q, t)
                    break
            else:
                raise AssertionError
        self.finish_pinned()

    def finish_pinned(self):
        active = [i for i in self.low if i != self.x]
        frozen = self.rows[self.x]
        slots = [v for v in range(1, 3*self.n+1) if v not in frozen]
        u = next(v for v in slots if self.fits(v))
        if self.owner(u) in active:
            self.stats['mixed compression'] += 1
            while True:
                free = next(v for v in slots if self.owner(v) not in active)
                last = max(max(self.rows[i]) for i in active)
                if free > last:
                    break
                self.sweep(self.high, free)
                self.exchange(last, free)
            if u < free:
                self.sweep(self.high, free)
                self.sweep(active, u)
        if self.h != u:
            self.sweep(self.high, u)
        self.take(u)

    def below(self):
        D = min(self.ds[i] for i in self.high)
        k = self.D+1-D
        assert 1 <= k <= min(self.b, self.m-1)
        assert all(d >= D+j for j, d in enumerate(sorted(self.ds[self.m:])[-k:], 1))
        assert sum(max(self.rows[i]) <= D for i in self.low if i != self.x) >= k
        for u in range(1, k+1):
            if self.owner(u) not in self.low:
                t = next(max(self.rows[i]) for i in self.low
                         if i != self.x and k < max(self.rows[i]) <= D)
                self.exchange(t, u)
        self.finish_pinned()

    def stage(self):
        a, D, m = self.a, self.D, self.m
        H, F = D+1-a, D+1-2*a
        if self.owner(1) in self.high:
            self.short_exchange(max(self.rows[0]), 1)
        if m == 1:
            # Compress to the first three dates, then reverse the compression of the target.
            target = {1, H, H+1}
            while self.rows[0] != {1, 2, 3}:
                self.short_exchange(max(self.rows[0]), min({1, 2, 3}-self.rows[0]))
            steps = []
            while target != {1, 2, 3}:
                u, v = max(target), min({1, 2, 3}-target)
                steps.append((u, v))
                target ^= {u, v}
            for u, v in reversed(steps):
                self.short_exchange(v, u)
            return 0
        while True:
            i = max(self.low, key=lambda j: min(self.rows[j]))
            f, s, t = sorted(self.rows[i])
            if f >= F:
                break
            if s <= a:
                self.stats['advance by second'] += 1
                w = next(u for u in range(a+1, a+s+1)
                         if self.owner(u) in self.high or
                         (self.owner(u) != i and u == max(self.rows[self.owner(u)])))
                self.short_exchange(f, w)
            else:
                j = self.owner(a)
                if j in self.low and max(self.rows[j]) > a+f:
                    self.stats['shorten third'] += 1
                    v = max(self.rows[j])
                    w = next(u for u in range(a+1, a+f+1)
                             if self.owner(u) in self.high or
                             (u == max(self.rows[self.owner(u)]) and
                              need(self.rows[self.owner(u)] ^ {u, v}) <= a))
                    self.short_exchange(v, w)
                self.short_exchange(f, a)
        ready = [j for j in self.low if sorted(self.rows[j])[1] >= H]
        if ready:
            i = ready[0]
        else:
            if t < H:
                self.short_exchange(t, H+1)
            self.short_exchange(s, H+1 if t == H else H)
        if self.owner(2) in self.high:
            self.short_exchange(max(self.rows[next(j for j in self.low if j != i)]), 2)
        assert sorted(self.rows[i])[1] >= H
        return i

    def solve(self):
        D, b = self.D, self.b
        self.prefix()
        if self.x is None:
            return
        if self.h <= D:
            self.stats['late branch'] += 1
            self.late_pair()
            return
        self.stats['prefix branch'] += 1
        self.canonical()
        self.free_donor()
        i = self.stage()
        order = self.ordered()
        early = sorted(min(self.rows[j]) for j in order if j != self.x)
        assert early[0] >= 2 and early[-1] >= b+1
        self.placements(dict(zip(order, [None] + early)))
        for k in range(b, 1, -1):
            self.exchange(D+b+k, self.h)
        self.take(early[-1])
        self.exchange(D+b+1, self.h)
        self.placements(dict(zip(order, early[:-1] + [None, early[-1]])))
        self.exchange(D+b, self.h)
        self.take(early[-1])
        for k in range(b-1, 0, -1):
            self.exchange(D+k, self.h)
        assert self.h == D+1
        last = max(self.rows[i])
        early.append(last)
        self.placements(dict(zip(order, [None if t == last else t for t in sorted(early)])))
        self.exchange(last, self.h)
        self.take(last)


def replay(a, m, rows, stats):
    c = Calendar(a, m, rows, stats)
    try:
        c.solve()
        assert c.x is c.h is None
        assert sum(move[0] == 'raise' for move in c.trace) <= 1
    except Exception:
        print('failed', a, m, rows, c.trace[-6:], c.rows, c.h, c.x)
        raise
    stats['starts'] += 1


def fill(a, m, n, small, hole):
    D = n+2*m-1
    free = sorted(set(range(1, 3*n+1)).difference(*small, {hole}))
    b = n-m
    rows = small + [set(free[j::b]) for j in range(b)]
    if any(need(row) > D for row in rows[m:]):
        return None
    return rows


def samples():
    stats = Counter()
    rng = Random(12345)
    for _ in range(5000):
        a = rng.randint(6, 22)
        m = rng.randint(1, a-5)
        n = rng.randint(a+1, ((3*m-1)*a)//m-2*m+1)
        D = n+2*m-1
        assert Fraction(m,a)+Fraction(n-m,D) <= 1
        x = rng.randint(1, a+1)
        y = x+rng.randint(1, a+1)
        case = rng.randrange(4)
        if case in (1, 3):
            y += a+1-x
            x = a+1
        if case in (2, 3):
            y = x+a+1
        z = y+rng.randint(1, a+1)
        if x <= a and y-x <= a:
            z = y+a+1
        free = set(range(1, 3*n+1))-{x, y, z}
        small = [{x,y}]
        for i in range(m-1):
            for tries in range(100):
                row = []
                for j in range(3):
                    base = row[-1] if row else 0
                    poss = sorted(set(range(base+1, base+a+1)) & free)
                    if not poss:
                        break
                    row.append(rng.choice(poss))
                if len(row) == 3:
                    small.append(set(row))
                    free.difference_update(row)
                    break
        if len(small) != m:
            continue
        rows = fill(a, m, n, small, z)
        if rows is None:
            continue
        for _ in range(2*n):
            i, j = rng.sample(range(m, n), 2)
            u, v = rng.choice(sorted(rows[i])), rng.choice(sorted(rows[j]))
            if max(need(rows[k] ^ {u, v}) for k in (i, j)) <= D:
                rows[i] ^= {u, v}
                rows[j] ^= {u, v}
        assert a < need({x, y, z}) <= a+1 and z <= 3*n
        if x == a+1 and y == 2*a+2:
            t = max(set(range(1, a+1))-{min(row) for row in small[1:]})
            j = next(j for j, row in enumerate(rows) if t in row)
            rows[0] ^= {x, t}
            rows[j] ^= {x, t}
        replay(a, m, rows, stats)
    print('common', dict(stats))


def origin_components():
    # Enumerate the graph, independently of Calendar.sweep. Keep only boards
    # where the new initial-wait test can improve on a uniform width.
    for b in range(1, 4):
        total = Counter()
        N = 3*b+1
        universe = (1 << N)-1
        for gaps in product((1, 2), repeat=N):
            s = [0, *accumulate(gaps)]
            width = max(s[j+b+1]-s[j] for j in range(1, 2*b+1))
            if width >= s[b+1]:
                continue
            deadlines = [max(width, s[j+1]) for j in range(1, b+1)]
            req = {sum(1 << (r-1) for r in row): need(s[r] for r in row)
                   for row in combinations(range(1, N+1), 3)}
            allowed = [{row for row in req if req[row] <= d} for d in deadlines]

            def enumerate_rows(remaining, prefix):
                if len(prefix) == b:
                    yield prefix, remaining
                    return
                for row in allowed[len(prefix)]:
                    if row & remaining == row:
                        yield from enumerate_rows(remaining ^ row, prefix+(row,))

            seen = set()
            for start, hole in enumerate_rows(universe, ()):
                if start in seen:
                    continue
                seen.add(start)
                todo = [(start, hole)]
                holes = 0
                while todo:
                    rows, h = todo.pop()
                    holes |= h
                    for i, row in enumerate(rows):
                        dates = row
                        while dates:
                            bit = dates & -dates
                            dates ^= bit
                            moved = row ^ bit ^ h
                            if moved not in allowed[i]:
                                continue
                            target = rows[:i]+(moved,)+rows[i+1:]
                            if target not in seen:
                                seen.add(target)
                                todo.append((target, bit))
                assert holes == universe
                total['components'] += 1
            total['states'] += len(seen)
        print('origin', b, dict(total))


def blocked_family():
    stats = Counter()
    for a in range(6, 13):
        for D in range(a+2, 2*a+1):
            for x, y in ([(x, x+a+1) for x in range(1, a+1)] +
                         [(a+1, y) for y in range(a+2, 2*a+2)] + [(a, 2*a+2)]):
                j = y-D
                if not 1 <= j < x:
                    continue
                for w in range(1, D+1):
                    if w in (j, x):
                        continue
                    rest = sorted(set(range(1, D+1)) - {x, j, w})
                    rows = [{x, y}, {j, w, D+w}]
                    rows.extend({k, D+k, 2*D+i} for i, k in enumerate(rest, 1))
                    replay(a, 1, rows, stats)
    print('blocked', dict(stats))


def projected():
    def lift(v):
        return v + int(v >= 16)

    rows = fill(6, 1, 8, [{2, 6}], 14)
    c = Calendar(6, 1, rows, Counter())
    c.solve()
    frozen = [{16, 26, 27}, {28, 29, 30}, {31, 32, 33}, {34, 35, 36}]
    physical = [{lift(v) for v in row} for row in rows] + frozen
    ds = [7]+[10]*7+[100]*4
    p = Calendar(7, 1, physical, Counter(), ds=ds)
    assert need(physical[0] | {14}) == 8 and sum(Fraction(1, d) for d in ds) <= 1
    p.check()
    for step, *args in c.trace:
        if step in ('hole', 'swap'):
            p.exchange(*map(lift, args))
        else:
            p.take(lift(args[0]))
        assert p.trace[-1][0] == step and p.rows[8:] == frozen
    assert p.x is p.h is None
    print('projected', dict(p.stats))


def mixed_samples():
    rng = Random(31508)
    stats = Counter()
    for _ in range(5000):
        a = rng.randint(7, 20)
        m = rng.randint(2, a-5)
        n = rng.randint(a+1, ((3*m-1)*a)//m-2*m+1)
        D, b = n+2*m-1, n-m
        x = rng.randint(1, a+1)
        y = x + rng.randint(1, a+1)
        if y == 2*a+2:
            x = a
        hole = rng.choice(sorted(set(range(1, 3*n+1)) - {x, y}))
        small = [{x, y}]
        free = set(range(1, 3*n+1)) - {x, y, hole}
        for i in range(m-1):
            for tries in range(40):
                row = []
                for j in range(3):
                    base = row[-1] if row else 0
                    poss = sorted(set(range(base+1, base+a+1)) & free)
                    if not poss:
                        break
                    row.append(rng.choice(poss))
                if len(row) == 3:
                    small.append(set(row))
                    free.difference_update(row)
                    break
        if len(small) != m:
            continue
        # Mix rows that fit D with triples requiring a larger deadline.
        dates = sorted(free)
        if rng.randrange(3) == 0:
            rng.shuffle(dates)
        big = [set(dates[j::b]) for j in range(b)]
        ds = [a]*m + [max(D, need(row)) for row in big]
        if min(ds[m:]) != D:
            continue
        if max(ds) == D:
            ds[-1] += 1
        assert sum(Fraction(1, d) for d in ds) <= 1
        c = Calendar(a, m, small+big, stats, ds=ds)
        if len({ds[i] for i in c.high for v in c.rows[i] if c.fits(v)}) == 1:
            stats['same available'] += 1
        c.mixed()
        assert c.x is c.h is None
        assert all(s[0] in ('swap', 'hole', 'finish') for s in c.trace)
        stats['starts'] += 1
    print('mixed', dict(stats))


def below_samples():
    rng = Random(2708)
    stats = Counter()
    for _ in range(2000):
        a = rng.randint(8, 18)
        m = rng.randint(3, a-5)
        k = rng.randint(2, m-1)
        n = rng.randint(a+1, 2*a)
        D = n+2*m-k
        b = n-m
        x = rng.randint(1, a)
        y = x+a+1
        slots = sorted(set(range(1, 3*n+1)) - {x, y})
        hole = rng.choice(slots)
        slots.remove(hole)
        small = [{x, y}]
        for i in range(m-1):
            row = set()
            for j in range(3):
                v = rng.choice(slots[:min(5, len(slots))])
                row.add(v)
                slots.remove(v)
            if need(row) > a:
                break
            small.append(row)
        if len(small) < m or sum(max(r) <= D for r in small[1:]) < k:
            continue
        big = [set(slots[j::b]) for j in range(b)]
        ds = [a]*m + [max(D, need(row)) for row in big]
        if k >= b:
            continue
        for j in range(1, k+1):
            ds[-k+j-1] = max(ds[-k+j-1], D+j)
        if min(ds[m:]) != D or sum(Fraction(1, d) for d in ds) > 1:
            continue
        c = Calendar(a, m, small+big, stats, ds=ds)
        c.below()
        assert c.x is c.h is None
        assert all(s[0] in ('swap', 'hole', 'finish') for s in c.trace)
        stats['starts'] += 1
        stats['k='+str(k)] += 1
    print('below', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    origin_components()
    projected()
    blocked_family()
    mixed_samples()
    below_samples()
    samples()
