#!/usr/bin/env python3
"""One below the sorted boundary, at least three shortest tasks."""
from collections import Counter
from fractions import Fraction
from random import Random

from check_hall_equal_donors import Calendar, need
from check_hall_one_short import order_tail


class Layer(Calendar):
    def __init__(self, a, m, rows, ds, stats):
        super().__init__(a, m, rows, stats, ds)
        self.D -= 1  # D = n+2m-2
        self.T = 3*self.n
        assert self.x == 0 and m >= 2 and a >= m+5 and self.n > a
        if m == 2:
            assert max(rows[1]) <= self.D
            assert max(rows[0]) <= self.D or max(ds) >= self.D+2
        assert min(ds[m:]) == self.D and ds[:m] == [a]*m

    def late(self):
        return [v for i in self.low for v in self.rows[i] if v > self.D]

    def dup(self):
        return [i for i in self.high if sorted(self.rows[i])[1] <= self.D]

    def left(self):
        """Pull one step if a repeated or represented duplicate is available."""
        p, h = self.h-self.D, self.h
        assert p >= 1
        for i in self.high:
            w = [v for v in self.rows[i] if p <= v < h]
            if len(w) >= 2:
                self.exchange(max(w), h)
                return True
        for i in self.dup():
            if any(p <= v < h for v in self.rows[i]):
                self.exchange(min(self.rows[i]), h)
                return True
        return False

    def pin(self):
        D = self.D
        while not any(max(self.rows[i]) <= D for i in range(1, self.m)):
            lasts = sorted(max(self.rows[i]) for i in range(1, self.m))
            if self.h <= D:
                self.exchange(lasts[-1], self.h)
                continue
            if self.left():
                continue
            i, = self.dup()
            f, s, v = sorted(self.rows[i])
            p = self.h-D
            assert s < p
            if v > self.h:
                self.stats['missing straddles'] += 1
                self.exchange(f, self.h)
                continue
            assert v < p and len(self.late()) == 3
            self.stats['missing early'] += 1
            t = lasts[0]
            for k in range(t-D, p):
                if k == v:
                    continue
                q = min(u for u in self.rows[self.owner(k)] if u > k)
                if q < t:
                    self.exchange(q, t)
                    break
            else:
                raise AssertionError('no earlier successor')
        i = next(i for i in range(1, self.m) if max(self.rows[i]) <= D)
        for v in range(1, 4):
            if self.owner(v) not in self.low:
                self.exchange(max(self.rows[i]), v)

    def normalize(self):
        while len(self.late()) >= 2:
            if self.h > self.D:
                assert self.left()
            else:
                self.exchange(max(max(self.rows[i]) for i in range(1, self.m)), self.h)
        while self.h <= self.D or self.dup():
            if self.h > self.D:
                assert self.left()
            else:
                i = next(i for i in self.high if min(self.rows[i]) > self.D)
                self.exchange(max(self.rows[i]), self.h)
        self.exchange(self.T, self.h)

    def rematch(self, dates):
        """Assign the firsts of the working rows in their current tail order."""
        assert len(dates) == len(self.work)
        current = {i: min(self.rows[i]) for i in self.work}
        assert set(dates) == set(current.values())
        targets = dict(zip(self.work, dates))
        for i in sorted(self.work, key=lambda j: sorted(self.rows[j])[1]-self.ds[j], reverse=True):
            v = targets[i]
            u = current[i]
            if u != v:
                j = next(j for j in current if current[j] == v)
                self.exchange(u, v)
                current[i], current[j] = v, u

    def sort_early(self):
        self.rematch(sorted(min(self.rows[i]) for i in self.work))

    def align(self):
        D = self.D
        self.out = None
        if not self.late():
            self.out, = [i for i in self.high if min(self.rows[i]) > D]
            M = self.out
            if D+1 not in self.rows[M]:
                self.stats['displaced helper'] += 1
                c = min(self.rows[M])
                slots = [u for u in range(D+1, self.T) if u != c]
                order_tail(slots, self.owner, self.exchange, self.stats)
                if D+1 not in self.rows[M]:
                    f = min(self.rows[M])
                    assert f <= D+self.b+1
                    self.work = [self.owner(v) for v in slots[:self.b] if self.owner(v) != M]
                    dates = sorted(min(self.rows[i]) for i in self.work)
                    self.rematch(dates[-1:]+dates[:-1])
                    self.exchange(f, D+1)
            omit = D+1
        else:
            omit, = self.late()
        self.tail = [u for u in range(D+1, self.T) if u != omit]
        order_tail(self.tail, self.owner, self.exchange, self.stats)
        self.order = [self.owner(v) for v in self.tail[:self.b]]
        self.work = [i for i in self.order if i != self.out]
        self.sort_early()
        if self.out is not None:
            # Keep D+1 fixed and move the helper to the last position.
            j = self.order.index(self.out)
            for k in range(j, self.b-1):
                self.exchange(self.tail[k], self.tail[k+1])
                self.exchange(self.tail[self.b+k], self.tail[self.b+k+1])
                self.order[k], self.order[k+1] = self.order[k+1], self.order[k]
            self.work = self.order[:-1]
        K = len(self.work)
        same = next(d for d, count in Counter(self.ds[i] for i in self.work).items()
                    if count >= 2)
        for dest in (0, K-1):
            j = next(j for j in range(int(dest != 0), K)
                     if self.ds[self.order[j]] == same)
            step = 1 if j < dest else -1
            while j != dest:
                i, k = self.order[j], self.order[j+step]
                for u, v in zip(sorted(self.rows[i]), sorted(self.rows[k])):
                    self.exchange(u, v)
                self.order[j], self.order[j+step] = k, i
                j += step
        self.work = self.order[:K]
        self.K = K

    def simulated(self, u, v):
        """Release date u of a short row by using a long first visit at v."""
        dates = {min(self.rows[j]) for j in self.work}
        assert v in dates
        w = min(u, v)
        desired = sorted((dates-{v}) | {w})
        desired[desired.index(w)] = v
        self.rematch(desired)
        self.exchange(u, v)

    def free(self, u, active, locked, actual=False):
        # Preserve the locked early dates, even those belonging to active rows.
        if self.owner(u) not in active:
            return
        self.stats['free'] += 1
        board = [v for v in range(1, self.D+1) if v not in locked and
                 (self.owner(v) in active or self.owner(v) not in self.low)]

        def move(t, v):
            if actual:
                self.sweep(self.high, v)
                self.exchange(t, v)
            else:
                self.simulated(t, v)

        while True:
            v = next(z for z in board if self.owner(z) not in active)
            t = max(max(self.rows[i]) for i in active)
            if t < v:
                break
            move(t, v)
        if u >= v:
            return
        self.stats['sweep'] += 1
        k, j = len(active), board.index(v)

        def slide(i):
            nonlocal j
            move(board[i], board[j])
            j = i

        def back(stop):
            seen = {}
            for i in range(j-1, max(stop, j-k-2), -1):
                r = self.owner(board[i])
                if r in seen:
                    slide(seen[r])
                    return
                seen[r] = i
            raise AssertionError('missing repetition')

        while j:
            if j <= k:
                slide(j-1)
            else:
                back(-1)
        for i in range(1, board.index(u)+1):
            r = self.owner(board[i])
            if need(self.rows[r] ^ {board[j], board[i]}) > self.a:
                slide(board.index(max(self.rows[r])))
                while j > i+k:
                    back(i)
            slide(i)

    def donor(self, actual):
        frozen = {0} | {i for i in self.low if max(self.rows[i]) > self.D}
        active = set(self.low)-frozen
        u = next(t for t in range(3, self.D+1) if self.fits(t) and self.owner(t) not in frozen)
        self.free(u, active, {1, 2}, actual)
        if actual:
            self.sweep(self.high, u)
            self.take(u)
        else:
            dates = sorted({min(self.rows[i]) for i in self.work}-{u})
            self.rematch([u]+dates)
            self.take(u)
            self.take(dates[-1])
            self.work = self.order[:self.K-1]
            self.sort_early()


    def stage(self):
        a, D = self.a, self.D
        w = self.tail[0]
        fixed = {j for j in self.low if max(self.rows[j]) > D}
        if fixed:
            i, = fixed
            if w == 3*a-1 and sorted(self.rows[i])[:2] == [a, 2*a-1]:
                self.stats['edge move'] += 1
                self.free(2*a, set(self.low)-fixed, {1})
                self.simulated(2*a-1, 2*a)
        forbidden = {1}.union(*(self.rows[j] for j in fixed))
        R = next(i for i in self.low if i not in fixed and 1 not in self.rows[i])
        allowed = [v for v in range(2, D+1) if v not in forbidden]
        f = max(v for v in allowed if v <= a)
        s = next(v for v in allowed if f < v <= min(f+a, D-3 if fixed else D-1) and v >= w-a)
        t = max(allowed)
        assert need({f,s,t}) <= a and t >= D-2

        def put(x, y):
            self.free(y, set(self.low)-fixed-{R}, {1})
            self.simulated(x, y)

        first3 = set(allowed[:3])
        while self.rows[R] != first3:
            put(max(self.rows[R]), min(first3-self.rows[R]))
        target, steps = {f,s,t}, []
        while target != first3:
            x, y = max(target), min(first3-target)
            steps.append((y, x))
            target ^= {x,y}
        for x, y in reversed(steps):
            put(x, y)
        P = next(i for i in self.low if i != R and i not in fixed)
        for v in (2,3):
            if self.owner(v) in self.high:
                self.simulated(max(self.rows[P]), v)
        assert self.rows[R] == {f,s,t}
        return t

    def shift(self, t):
        K, b = self.K, self.b
        e = sorted(min(self.rows[i]) for i in self.work)
        self.rematch(e[-1:]+e[:-1])
        for j in reversed(range(2*b)):
            if self.owner(self.tail[j]) == self.x:
                self.take(e[-1])
            self.exchange(self.tail[j], self.h)
        assert self.h == self.tail[0] and self.x == self.order[K-1]
        self.exchange(t, self.h)
        self.take(t)

    def solve(self):
        self.pin()
        ds = sorted(self.ds[self.m:])
        if ds[-2] >= self.D+1 and ds[-1] >= self.D+2:
            self.stats['two helpers'] += 1
            self.finish_pinned()
            return
        self.normalize()
        if self.late() and ds[-1] >= self.D+2:
            self.stats['large helper'] += 1
            self.donor(True)
            return
        self.stats['L='+str(len(self.late()))] += 1
        self.align()
        self.donor(False)
        self.shift(self.stage())


def verify_word(rows, ds, trace):
    """Reconstruct a chronological word, independently of the row mutations."""
    word = [None]*(3*len(rows)+1)
    for i, row in enumerate(rows):
        for t in row:
            assert word[t] is None
            word[t] = i
    deficit = 0
    for kind, u, *rest in trace:
        assert deficit is not None
        if kind in ('hole', 'swap'):
            v, = rest
            assert word[u] not in (None, deficit) and word[v] not in (word[u], deficit)
            assert (kind == 'hole') == (word[v] is None)
            word[u], word[v] = word[v], word[u]
        else:
            assert not rest and kind in ('raise', 'equal', 'finish')
            assert (kind == 'finish') == (word[u] is None)
            if word[u] is not None:
                assert word[u] != deficit and ds[word[u]] >= ds[deficit]
                assert (kind == 'raise') == (ds[word[u]] > ds[deficit])
            word[u], deficit = deficit, word[u]
        counts = [0]*len(rows)
        last = [0]*len(rows)
        for v, i in enumerate(word[1:], 1):
            if i is not None:
                if i != deficit:
                    assert v-last[i] <= ds[i]
                counts[i] += 1
                last[i] = v
        assert all(c == 3-(i == deficit) for i, c in enumerate(counts))
    assert deficit is None


def check(a, m, rows, ds, stats):
    c = Layer(a, m, rows, ds, stats)
    try:
        c.solve()
        assert c.h is c.x is None
        assert sum(s[0] == 'raise' for s in c.trace) <= 1
        verify_word(rows, ds, c.trace)
        stats['cases'] += 1
    except Exception:
        print('failed', a, m, rows, ds, c.trace[-10:], c.rows, c.h, c.x, flush=True)
        raise


def samples(trials=4000, actual=False, two=False):
    rng = Random(48321)
    stats = Counter()
    for _ in range(trials):
        a = rng.randint(8, 18)
        m = 2 if two else rng.randint(3, a-5)
        n = rng.randint(a+1, ((3*m-2)*a)//m-2*m+2)
        b, D, T = n-m, n+2*m-2, 3*n
        x = rng.randint(1, a)
        y = x+rng.randint(1, a+1)
        style = rng.randrange(4)
        if style == 1:
            y = x+a+1
        if style == 2:
            x, y = a+1, rng.randint(a+2, 2*a+1)
        if style == 3:
            x, y = rng.randint(a-m+1, a), 2*a+2
        h = rng.choice(sorted(set(range(1, T+1))-{x,y}))
        if actual:
            if style == 3:
                x = a+1
            h = y+(a+1 if x <= a and y-x <= a else rng.randint(1,a+1))
            assert need([x,y,h]) == a+1
        rows = [{x,y}]
        free = set(range(1, T+1))-{x,y,h}
        for i in range(1, m):
            for attempt in range(24):
                row = []
                for j in range(3):
                    base = row[-1] if row else 0
                    cand = sorted(free & set(range(base+1,base+a+1)))
                    if not cand:
                        break
                    row.append(rng.choice(cand))
                if len(row) == 3:
                    rows.append(set(row))
                    free -= set(row)
                    break
        if len(rows) < m:
            continue
        tail = sorted(free)
        if rng.randrange(6) == 0:
            rng.shuffle(tail)
        rows.extend(set(tail[i::b]) for i in range(b))
        ds = [a]*m+[max(D,need(row)) for row in rows[m:]]
        if min(ds[m:]) != D:
            continue
        if rng.randrange(3) == 0:
            ds[-1] = max(ds[-1], D+rng.randint(1,5))
        if sum(Fraction(1,d) for d in ds) > 1:
            continue
        if actual and style == 3:
            t = max(set(range(1,a+1)) - {min(r) for r in rows[1:m]})
            j = next(i for i,row in enumerate(rows) if t in row)
            rows[0] ^= {x,t}
            rows[j] ^= {x,t}
        if two and (max(rows[1]) > D or max(rows[0]) > D and max(ds) < D+2):
            continue
        check(a,m,rows,ds,stats)
    label = 'two-short subset' if two else ('tightenings' if actual else 'partial')
    print(label,dict(stats),flush=True)


def targeted():
    stats = Counter()
    # Both types of the omitted label in the initial pinning argument.
    for p in (3, 4):
        a, m, D, T = 12, 3, 17, 39
        rows = ([{6,10},{3,7,18},{4,8,19},{1,2,21}] if p == 3 else
                [{7,20},{4,8,18},{5,9,19},{1,2,3}])
        free = sorted(set(range(1,T+1)).difference(*rows,{D+p}))
        rows.extend(set(free[j::9]) for j in range(9))
        ds = [a]*m+[max(need(r),D) for r in rows[m:]]
        assert sum(Fraction(1,d) for d in ds) <= 1
        check(a,m,rows,ds,stats)
    # The exceptional second date and an unrepresented large helper.
    for D in (36,37):
        a,m = 13,8
        b = D-3*m+2
        T = 3*(m+b)
        rows = [{4,5}]+([{13,25,37}] if D==36 else [])
        days = ([1,2,3]+list(range(6,13))+list(range(14,25)))[:3*(m-len(rows))]
        q = len(days)//3
        rows.extend(set(days[j::q]) for j in range(q))
        if D==37:
            rows.append({D+2,D+12,D+26})
        free = sorted(set(range(1,T)).difference(*rows))
        q = len(free)//3
        rows.extend(set(free[j::q]) for j in range(q))
        ds = [a]*m+([D]+[D+1]*(b-1) if D==36 else [1000]+[D]*(b-1))
        assert sum(Fraction(1,d) for d in ds) <= 1
        check(a,m,rows,ds,stats)
    for key in ('missing straddles','missing early','edge move','displaced helper'):
        assert stats[key] > 0
    print('targeted',dict(stats),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    targeted()
    samples()
    samples(actual=True)
    samples(1500, two=True)
