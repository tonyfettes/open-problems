#!/usr/bin/env python3
"""Test the adjacent-deadline construction for 4 <= e <= W/100."""

import argparse
from collections import Counter
from fractions import Fraction as F
from math import ceil
from random import Random
from check_second_visit_exchange import audit, core, restore


def loss_cost(w, losses):
    return sum((F(n * v, 2 * w - v) for v, n in Counter(losses).items()), F())


def plan(w, e, h, bp, cs):
    b, c = len(bp), len(cs)
    z = min(c, e - 3)
    for j in range(z):
        z = min(z, j + max(0, cs[-j - 1] - 3 * w - 2))
    late = min(sum(x >= 2 * w for x in bp) // 2, (e - z - 3) // 2)
    for j in range(late):
        late = min(late, j + max(0, bp[-j - 1] - 2 * w - 2 - z))
    end = b - 2 * late
    losses = [max(0, 2 * w - x) for x in bp[:end]]
    S = loss_cost(w, losses)
    assert end >= 3
    d = 1 if h <= losses[-2] + 1 else 2
    g = b - 2 * e + 2 * (late + z + d)
    assert g >= 1 if d == 1 else g >= -1
    if d == 2 and not late + z and (g <= 0 or g == 1 and S > F(54, 100)):
        return 3, 0, 0, g + 2, losses, S
    if g == 0:
        assert late + z == 1 and S <= F(8, 100)
    elif S > F(54 * g, 100):
        assert d == 2 and not late + z and g in (2, 3) and h >= losses[0] + 2
    return d, z, late, g, losses, S


def allocate(w, g, m, losses, batches, events):
    """Return step indices for each path. Single-step exceptions are marked."""
    A = losses[g::2]
    assert len(A) == m
    paths = [[] for _ in range(g)]
    special = set()
    if batches:
        events["alternating"] += 1
        return [list(range(j, m, g)) for j in range(g)], special
    assert loss_cost(w, losses) <= F(54 * g, 100)
    i = 0
    for j in range(g):
        room = 92 * w // 100 - losses[j]
        while i < m and A[i] <= room:
            room -= A[i]
            paths[j].append(i)
            i += 1
        if i < m and not paths[j]:
            assert i >= j
            paths[j].append(i)
            special.add(j)
            i += 1
    assert i == m
    events["exceptional steps"] += len(special)
    return paths, special


def calendar(w, e, h, bp, cs, events):
    b, c = len(bp), len(cs)
    r = (2 * b + c - e) // 3
    a = w - r
    assert 3 * r == 2 * b + c - e and 0 < h < a and 4 <= e <= w // 100
    assert 0 < c < e <= b < 3 * e and bp == sorted(bp) and cs == sorted(cs)
    assert all(
        3 * w + e + i <= 2 * x and 3 * x <= 6 * w + 2 * e - 2 for i, x in enumerate(bp)
    )
    assert all(
        6 * w + 2 * e + 2 * i + 1 <= 3 * x and x < 3 * w + e for i, x in enumerate(cs)
    )
    d, z, L, g, loss, S = plan(w, e, h, bp, cs)
    events[f"d{d}"] += 1
    events["both cuts"] += bool(z and L)
    events["late singles"] += bool(z)
    events["late pairs"] += bool(L)
    active = list(range(len(loss)))
    pairs = [None] * b
    singles = []
    paid = []
    ordinary = []
    used = set()
    tails = []
    if d == 1:
        paid = [(w + 1, 2 * w + 1, 3 * w + 1)]
    elif d == 2:
        paid = [(w, 2 * w + 1, 3 * w + 1), (w + 1, 2 * w + 2, 3 * w + 2)]
    else:
        paid = [
            (w - 1, 2 * w, 3 * w + 1),
            (w, 2 * w + 1, 3 * w + 2),
            (w + 1, 2 * w + 2, 3 * w + 3),
        ]

    def steps(key, indices, start, delta, exception=None):
        for i in indices:
            j, k = active[2 * i : 2 * i + 2]
            x = (
                exception
                if exception is not None
                else max(start, key + loss[j] + int(d == 3 and g == 3))
            )
            while x in used:
                x += 1
            assert x >= start and x >= key + loss[j] and x <= w - d + 1
            used.add(x)
            t = x + int(x >= y)
            assert t <= w - loss[k]
            pairs[j] = (x, 2 * w + key)
            tails.append((key, k, w + t))
            key = x + delta * int(x >= y)
        return key

    if d <= 2:
        m = e - z - 2 * L - 2 * d + 1
        s = g + L + d
        t, rest = divmod(s - c + z, 3)
        assert not rest
        fake = max(-t, 0)
        pad = max(z, fake)
        Q = d + L + pad
        P = Q + g
        assert (not g or 2 * Q <= e + g) and P <= 5 * e
        events["extra columns"] += bool(fake)
        events["retired"] += t > 0
        for i in range(1, z + 1):
            singles.append(3 * w + d + i)
        for i in range(1, L + 1):
            v = d + z + i
            pairs[b - 2 * L + i - 1] = (w + v, 3 * w + v)
            pairs[b - L + i - 1] = (2 * w + v, 3 * w + e - L + i)
        holes = (
            list(range(1, d + 1))
            + list(range(d + z + 1, d + z + L + 1))
            + list(range(Q + 1, P + 1))
        )
        for x in range(1, P + 1):
            if x in holes:
                continue
            row = (x, w + x, 2 * w + x)
            if x <= d + min(fake, z) or x > d + z + L:
                singles.extend(row)
            else:
                ordinary.append(row)
        for i in range(max(0, t)):
            ordinary.append(tuple(holes[3 * i : 3 * i + 3]))
        singles.extend(holes[3 * max(0, t) :])
        y = w + 1
        if d == 2:
            top = not g or S > F(54 * g, 100)
            j = 0 if top else len(loss) - 2
            del active[j : j + 2]
            y = w - loss[j] if g else max(w - h + 2, e + loss[j], 6 * e)
            assert e + loss[j] <= y <= w - loss[j] and w - y + 2 <= h
            pairs[j] = (w + y, 3 * w + e - L)
            pairs[j + 1] = (w + 2, 2 * w + y)
        assert len(active) == 2 * m + g
        if not g:
            events["high key"] += 1
            last = steps(y, range(m), P + 1, 1)
            pairs[1] = (w + 2, 2 * w + last)
        else:
            rem = [loss[i] for i in active]
            paths, special = allocate(
                w, g, m, rem, loss_cost(w, rem) > F(54 * g, 100), events
            )
            guards, active = active[:g], active[g:]
            for j in sorted(range(g), key=lambda j: j not in special):
                fixed = (w // 2 + j + 1) if j in special else None
                last = steps(Q + j + 1, paths[j], P + 1, 1, fixed)
                pairs[guards[j]] = (w + Q + j + 1, 2 * w + last)
        first = P + 1
    else:
        H = g
        q = (c - H) // 3
        assert 1 <= H <= 3 and c == H + 3 * q and q >= 0
        events[f"H{H}"] += 1
        m = e - 3
        if H == 1:
            y = min((w + 5) // 2, cs[-1] - 2 * w)
            small = y < (w + 5) // 2
            events["tight last single"] += small
            j = active.pop(-1 if small else 0)
            pairs[j] = (w + y, 3 * w + 4)
            pairs[active.pop(0)] = (1, 2)
            guard = active.pop(0)
            singles.append(2 * w + y)
            last = steps(y + 1, range(m - 1), y + 1, 2)
            pairs[guard] = (w + 2, 2 * w + last)
        else:
            y = max(5 * e, w - h + 2)
            singles.extend(range(1, H + 1))
            pairs[0] = (w + y, 2 * w + (y if H == 2 else y + 1))
            active = active[H:]
            if H == 2:
                last = steps(y + 1, range(m), y + 1, 2)
                pairs[1] = (w + 2, 2 * w + last)
            else:
                last = steps(3, range(0, m, 2), 4 + q, 2)
                pairs[1] = (w + 2, 2 * w + last)
                last = steps(y, range(1, m, 2), 4 + q, 2)
                pairs[2] = (w + 3, 2 * w + last)
        first = max(3, H + 1)
        for x in range(first, first + q):
            singles.extend((x, w + x, 2 * w + x))
        first += q
        assert first <= y
    for i, (key, j, day) in enumerate(sorted(tails), 1):
        v = d + z + L + i + int(d == 3 and g == 1)
        assert key + int(d == 3 and g == 3) >= v
        pairs[j] = (day, 3 * w + v)
    for x in range(first, w - d + 2):
        if x in used:
            continue
        if x >= y:
            paid.append((x, w + x + 1, 2 * w + x + d - 1))
        else:
            ordinary.append((x, w + x, 2 * w + x))
    assert len(paid) <= h and len(paid) + len(ordinary) == a and len(singles) == c
    return ordinary + paid + pairs + [(v,) for v in sorted(singles)]


def replay(w, e, bp, cs, h, events, restore_all=False):
    b, c = len(bp), len(cs)
    a = w - (2 * b + c - e) // 3
    try:
        ds = [w] * (a - h) + [w + 1] * h + bp + cs
        counts = [3] * a + [2] * b + [1] * c
        assert sum(F(n, d) for d, n in Counter(ds).items()) <= 1
        rows = calendar(w, e, h, bp, cs, events)
        audit(rows, ds, counts)
        if restore_all:
            actual, tail = core(ds)
            assert actual == counts
            restore(ds, rows, tail, Counter())
            events["restored"] += 1
        events["calendars"] += 1
    except Exception:
        print("Failed:", w, e, h, bp, cs, plan(w, e, h, bp, cs))
        raise


def samples(bound, trials, stride):
    rng = Random(3408859)
    events = Counter()
    for i in range(trials):
        e = rng.randint(4, bound)
        w = 100 * e + rng.choice([0, 1, rng.randint(1, 10 * e)])
        b = rng.choice([2 * e - rng.randint(-4, 5), rng.randrange(e, 3 * e)])
        if not e <= b < 3 * e:
            continue
        residue = (e - 2 * b) % 3
        c = rng.choice(range(residue or 3, e, 3))
        r = (2 * b + c - e) // 3
        a = w - r
        cap = (2 * e - 2) // 3
        cs = sorted(
            3 * w + rng.choice([0, 2, e - 1, rng.randrange(e)]) for _ in range(c)
        )
        if i % 3 == 0:
            cs = [3 * w + rng.choice([0, 2])] * c
        if i % 7 == 0:
            cs = [rng.randint(2 * w + (2 * (e + c) + 1) // 3, 3 * w)] * c
        bp = [2 * w + rng.choice([0, 2, cap, rng.randint(0, cap)]) for _ in range(b)]
        if i % 3 == 0:
            bp = [2 * w + 2] * b
        used = sum(F(n * w, d) for d, n in Counter(bp + cs).items())
        for j in range(rng.randint(0, b)):
            d = bp[j]
            room = r + F(a - 1, w + 1) - used + F(w, d)
            if room <= 0:
                break
            lo = max((3 * w + e + j + 1) // 2, ceil(w / room), bp[j - 1] if j else 0)
            if lo >= 2 * w:
                break
            v = rng.choice([lo, rng.randint(lo, 2 * w - 1)])
            used += F(w, v) - F(w, d)
            bp[j] = v
        lower = max(1, ceil((used - r) * (w + 1)))
        if lower >= a:
            continue
        h = rng.choice([lower, a - 1, rng.randint(lower, a - 1)])
        bp.sort()
        replay(w, e, bp, cs, h, events, events["calendars"] % stride == 0)
    print("seeded", dict(sorted(events.items())))


def targets():
    events = Counter()
    for e in (6, 11):
        w = 100 * e
        for H in range(1, 6):
            b = 2 * e - 6 + H
            c = H % 3 or 3
            a = w - (2 * b + c - e) // 3
            for delta in [0, 1]:
                bp = [2 * w + 2] * b
                cs = [3 * w + 2] * c
                if delta:
                    bp = [2 * w - w // 7] * min(3, H) + [2 * w + 2] * (b - min(3, H))
                replay(w, e, bp, cs, a - 1, events, True)
            if H == 1:
                replay(w, e, [2 * w + 2] * b, [2 * w + max(12, e)], a - 1, events, True)
            if H in (3, 4, 5):
                cost = F(3, 10) if H == 3 else F(32, 100)
                n = H
                bp = [ceil(2 * w / (1 + cost))] * n + [2 * w + 2] * (b - n)
                replay(w, e, bp, cs, a - 1, events, True)
    for e in [40]:
        w = 100 * e
        b = 2 * e - 6
        a = w - (2 * b + 3 - e) // 3
        replay(
            w,
            e,
            [2 * w + 2] * (b - 1) + [2 * w + 26],
            [3 * w + 2] * 3,
            a - 1,
            events,
            True,
        )
        replay(
            w,
            e,
            [2 * w + 2] * b,
            [3 * w + 2] * 2 + [3 * w + e - 1],
            a - 1,
            events,
            True,
        )
    for e, g in [(25, 2), (150, 3)]:
        w = 100 * e
        b = 2 * e + g - 4
        c = g - 1
        a = w - (2 * b + c - e) // 3
        val = ceil(2 * w / (1 + (F(g + 2, 3) - F(26, 1000)) / b))
        replay(w, e, [val] * b, [3 * w + 2] * c, a - 1, events, True)
    assert all(
        events[k]
        for k in (
            "H1",
            "H2",
            "H3",
            "alternating",
            "high key",
            "tight last single",
            "exceptional steps",
        )
    )
    print("targeted", dict(sorted(events.items())))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=12)
    parser.add_argument("--trials", type=int, default=100)
    parser.add_argument("--stride", type=int, default=100)
    args = parser.parse_args()
    if not __debug__ or args.bound < 4 or args.stride <= 0:
        parser.error("enable assertions, bound >= 4, stride > 0")
    targets()
    samples(args.bound, args.trials, args.stride)
