#!/usr/bin/env python3
"""Test the complete adjacent-triple construction for 4 <= e < 3W/4, W >= 17."""

import argparse
from collections import Counter
from fractions import Fraction as F
from math import ceil, floor
from random import Random
from check_second_visit_exchange import audit, core, restore


def loss_cost(w, bp):
    return sum(
        (F(n * (2 * w - x), x) for x, n in Counter(bp).items() if x < 2 * w),
        F(),
    )


def plan(w, e, h, bp, cs):
    b, c = len(bp), len(cs)
    ge2w = sum(x >= 2 * w for x in bp)
    L2 = min(ge2w // 2, (e - 3) // 2)
    for j in range(L2):
        L2 = min(L2, j + max(0, bp[-j - 1] - 2 * w - 2))
    assert b - 2 * L2 >= 4
    U2 = max(0, 2 * w - bp[b - 2 * L2 - 2])
    if h >= U2 + 2:
        d, L = 2, L2
    else:
        d = 1
        L = min(ge2w // 2, (e - 3) // 2)
        for j in range(L):
            L = min(L, j + max(0, bp[-j - 1] - 2 * w - 1))
    end = b - 2 * L
    assert end >= 4
    losses = [max(0, 2 * w - x) for x in bp[:end]]
    z_cap = (w - b + e - L - 2 * d) // 2
    assert z_cap >= 0
    z = min(c, e - 2 * L - 3, z_cap)
    for j in range(z):
        z = min(z, j + max(0, cs[-j - 1] - 3 * w - d - L))
    g = b - 2 * e + 2 * (L + z + d)
    m = e - z - 2 * L - 2 * d + 1
    assert m >= 0
    s = g + L + d
    t, rem = divmod(s - (c - z), 3)
    assert rem == 0
    n = max(0, -t)
    c_thr = (27 * w + 9) // 10
    c_minus = sum(1 for x in cs[: c - z] if x < c_thr)
    n_minus = max(0, c_minus - s - 2 * n) if n > 0 else 0
    Q = d + L + max(z, n_minus)
    P = Q + g
    n_after = max(0, n - max(z, n_minus))
    if d == 2 and not (L + z):
        assert g >= -1
        if g <= 0:
            return 3, 0, 0, g + 2, m, Q, P, t, n, n_minus, n_after, losses
        if g == 1:
            pos_cnt = sum(1 for i in range(m) if losses[1 + 2 * i] > 0)
            R = P + pos_cnt - 1
            if pos_cnt > 1 and (R >= w or loss_cost(w, bp) > F(3 * (w - R), 5 * w + R)):
                return 3, 0, 0, 3, m, Q, P, t, n, n_minus, n_after, losses
    else:
        assert g >= 0
    return d, z, L, g, m, Q, P, t, n, n_minus, n_after, losses


def calendar(w, e, h, bp, cs, events):
    b, c = len(bp), len(cs)
    r = (2 * b + c - e) // 3
    a = w - r
    assert w >= 17 and 4 <= e and 4 * e < 3 * w
    assert 3 * r == 2 * b + c - e and 0 < h < a
    assert 0 < c < e < b < 3 * e and b + c < 3 * a and 2 * (b + c) <= 3 * w + e - 2
    assert 5 * a > 2 * w and bp == sorted(bp) and cs == sorted(cs)
    assert all(
        3 * w + e + i <= 2 * x and 3 * x <= 6 * w + 2 * e - 2
        for i, x in enumerate(bp)
    )
    assert all(
        6 * w + 2 * e + 2 * i + 1 <= 3 * x and x < 3 * w + e
        for i, x in enumerate(cs)
    )

    d, z, L, g, m, Q, P, t, n, n_minus, n_after, loss = plan(w, e, h, bp, cs)
    events[f"d{d}"] += 1
    events["late pairs"] += bool(L)
    events["late singles"] += bool(z)
    events["both cuts"] += bool(L and z)
    events["split singles"] += bool(n_after)
    events["short singles"] += bool(n_minus)

    end = b - 2 * L
    pairs = [None] * b
    singles = []
    paid = []
    ordinary = []
    used = set()
    tails = []

    if d == 3:
        H = g
        q, rem = divmod(c - H, 3)
        assert 1 <= H <= 3 and rem == 0 and q >= 0
        events[f"H{H}"] += 1
        paid = [
            (w - 1, 2 * w, 3 * w + 1),
            (w, 2 * w + 1, 3 * w + 2),
            (w + 1, 2 * w + 2, 3 * w + 3),
        ]
        m3 = e - 3

        def step_d3(key, pj, pk, start, bump, allow_m1=False):
            if (
                allow_m1
                and bp[pj] >= 2 * w + 1
                and key - 1 >= start
                and (key - 1) not in used
            ):
                x = key - 1
            else:
                x = max(start, key + loss[pj] + bump)
                while x in used:
                    x += 1
            assert x <= w - 2
            used.add(x)
            pairs[pj] = (x, 2 * w + key)
            tails.append((key, pk, w + x + int(x >= y)))
            return x + 2 * int(x >= y)

        if H == 1:
            for col in range(3, 3 + q):
                singles.extend((col, w + col, 2 * w + col))
            first = 3 + q
            y0 = (w + 5) // 2
            y = min(y0, cs[-1] - 2 * w)
            events["tight last single"] += y < y0
            singles.append(2 * w + y)
            if y == y0:
                pairs[0] = (w + y, 3 * w + 4)
                pairs[1] = (1, 2)
                g_idx = 2
                rem_idx = list(range(3, b))
            else:
                pairs[b - 1] = (w + y, 3 * w + 4)
                pairs[0] = (1, 2)
                g_idx = 1
                rem_idx = list(range(2, b - 1))
            step_pairs = [(rem_idx[2 * i], rem_idx[2 * i + 1]) for i in range(m3 - 1)]
            pos_steps = [st for st in step_pairs if loss[st[0]] > 0]
            zero_steps = [st for st in step_pairs if loss[st[0]] == 0]
            key = y + 1
            for pj, pk in pos_steps:
                key = step_d3(key, pj, pk, y, 0)
            extra = max(
                0, (w - y + 2 - len(pos_steps)) - h, len(zero_steps) - (y - first)
            )
            events["H1 consecutive"] += bool(extra)
            z_sorted = sorted(zero_steps, key=lambda st: -(bp[st[0]] >= 2 * w + 1))
            for pj, pk in z_sorted[:extra]:
                key = step_d3(key, pj, pk, y, 0, allow_m1=True)
            for (pj, pk), x in zip(z_sorted[extra:], range(first, y)):
                used.add(x)
                pairs[pj] = (x, 2 * w + x)
                tails.append((x, pk, w + x))
            pairs[g_idx] = (w + 2, 2 * w + key)
            tail_base = 5
        elif H == 2:
            singles.extend([1, 2])
            first = 3 + q
            y = max(first, w - h + 2)
            if w + y <= bp[0]:
                g_a, g_b = 0, 1
                step_pairs = [(2 + 2 * i, 3 + 2 * i) for i in range(m3)]
            else:
                g_a, g_b = b - 1, 0
                step_pairs = [(1 + 2 * i, 2 + 2 * i) for i in range(m3)]
            pos_steps = [st for st in step_pairs if loss[st[0]] > 0]
            zero_steps = [st for st in step_pairs if loss[st[0]] == 0]
            if q >= 1:
                events["H2 moved single"] += 1
                singles.extend((3, w + 3, 2 * w + y + 1))
                for col in range(4, 3 + q):
                    singles.extend((col, w + col, 2 * w + col))
                pairs[g_a] = (w + y, 2 * w + y)
                g_run, g_start = g_b, w + 2
                key = 3
            else:
                events["H2 swapped"] += 1
                pairs[g_b] = (w + 2, 2 * w + y)
                g_run, g_start = g_a, w + y
                key = y + 1
            for pj, pk in pos_steps:
                key = step_d3(key, pj, pk, first, 0)
            avail_below = [x for x in range(first, y) if x not in used]
            for (pj, pk), x in zip(zero_steps[: len(avail_below)], avail_below):
                used.add(x)
                pairs[pj] = (x, 2 * w + x)
                tails.append((x, pk, w + x))
            for pj, pk in zero_steps[len(avail_below) :]:
                key = step_d3(key, pj, pk, first, 0, allow_m1=True)
            pairs[g_run] = (g_start, 2 * w + key)
            tail_base = 4
        else:  # H == 3
            singles.extend([1, 2, 3])
            for col in range(4, 4 + q):
                singles.extend((col, w + col, 2 * w + col))
            first = 4 + q
            y = max(first, w - h + 2)
            if w + y <= bp[0]:
                g0, g1, g2 = 0, 1, 2
                rem_idx = list(range(3, b))
            else:
                g0, g1, g2 = b - 1, 0, 1
                rem_idx = list(range(2, b - 1))
            step_pairs = [(rem_idx[2 * i], rem_idx[2 * i + 1]) for i in range(m3)]
            pos_steps = [st for st in step_pairs if loss[st[0]] > 0]
            zero_steps = [st for st in step_pairs if loss[st[0]] == 0]
            if q >= 1 and cs[-1] >= 2 * w + y + 1:
                events["H3 moved single"] += 1
                singles.remove(2 * w + 4)
                singles.append(2 * w + y + 1)
                pairs[g0] = (w + y, 2 * w + y)
                keys = [3, 4]
            else:
                pairs[g0] = (w + y, 2 * w + y + 1)
                keys = [3, y]
            for idx, (pj, pk) in enumerate(pos_steps):
                pi = idx % 2
                keys[pi] = step_d3(keys[pi], pj, pk, first, 1)
            avail_below = [x for x in range(first, y) if x not in used]
            for (pj, pk), x in zip(zero_steps[: len(avail_below)], avail_below):
                used.add(x)
                pairs[pj] = (x, 2 * w + x)
                tails.append((x, pk, w + x))
            for pj, pk in zero_steps[len(avail_below) :]:
                pi = 0 if keys[0] <= keys[1] else 1
                keys[pi] = step_d3(keys[pi], pj, pk, first, 1, allow_m1=True)
            pairs[g1] = (w + 2, 2 * w + keys[0])
            pairs[g2] = (w + 3, 2 * w + keys[1])
            tail_base = 4

        for idx, (_, pk, day) in enumerate(sorted(tails)):
            pairs[pk] = (day, 3 * w + tail_base + idx)
        for x in range(first, w - 1):
            if x not in used:
                if x >= y:
                    paid.append((x, w + x + 1, 2 * w + x + 2))
                else:
                    ordinary.append((x, w + x, 2 * w + x))
        assert len(paid) <= h and len(paid) + len(ordinary) == a and len(singles) == c
        return ordinary + paid + pairs + [(v,) for v in sorted(singles)]

    # d in {1, 2}
    if d == 1:
        paid = [(w + 1, 2 * w + 1, 3 * w + 1)]
    else:
        paid = [(w, 2 * w + 1, 3 * w + 1), (w + 1, 2 * w + 2, 3 * w + 2)]
    for i in range(1, L + 1):
        v = d + i
        pairs[b - 2 * L + i - 1] = (w + v, 3 * w + v)
        pairs[b - L + i - 1] = (2 * w + v, 3 * w + e - L + i)
    for i in range(1, z + 1):
        singles.append(3 * w + d + L + i)

    holes = list(range(1, d + L + 1)) + list(range(Q + 1, P + 1))
    n_before = min(n, max(z, n_minus))
    for x in range(d + L + 1, Q + 1):
        row = (x, w + x, 2 * w + x)
        if x <= d + L + n_before:
            singles.extend(row)
        else:
            ordinary.append(row)
    for i in range(max(0, t)):
        ordinary.append(tuple(holes[3 * i : 3 * i + 3]))
    singles.extend(holes[3 * max(0, t) :])

    use_alt = False
    use_g1_single = False
    if d == 2:
        if g == 0:
            j_sp = 0
            y = max(w - h + 2, e - L + loss[0], P + 1)
        else:
            j_sp = end - 2
            y = w - loss[j_sp]
            if g == 1 and L + z > 0:
                act_tmp = [i for i in range(end) if i not in (j_sp, j_sp + 1)]
                pos_tmp = sum(1 for i in range(m) if loss[act_tmp[1 + 2 * i]] > 0)
                R_tmp = P + pos_tmp - 1
                if pos_tmp > 1 and (
                    R_tmp >= w or loss_cost(w, bp[:end]) > F(3 * (w - R_tmp), 5 * w + R_tmp)
                ):
                    use_g1_single = True
                    if h >= loss[0] + 2:
                        j_sp = 0
                        y = w - loss[0]
            elif L == 0 and z == 0 and g in (2, 3):
                act_tmp = [i for i in range(end) if i not in (j_sp, j_sp + 1)]
                pos_tmp = sum(1 for i in range(m) if loss[act_tmp[g + 2 * i]] > 0)
                R_tmp = P + pos_tmp - 1
                if pos_tmp > g and (
                    R_tmp >= w
                    or loss_cost(w, bp[:end]) > g * F(3 * (w - R_tmp), 5 * w + R_tmp)
                ):
                    assert h >= loss[0] + 2
                    j_sp = 0
                    y = w - loss[0]
                    use_alt = True
        pairs[j_sp] = (w + y, 3 * w + e - L)
        pairs[j_sp + 1] = (w + 2, 2 * w + y)
        act = [i for i in range(end) if i not in (j_sp, j_sp + 1)]
    else:
        y = w + 1
        act = list(range(end))

    def step_d12(key, pj, pk, start, fixed=None):
        x = fixed if fixed is not None else max(start, key + loss[pj])
        while x in used:
            x += 1
        assert x >= start and x >= key + loss[pj] and x <= w - d + 1
        used.add(x)
        z_off = x + int(x >= y)
        assert z_off <= w - loss[pk]
        pairs[pj] = (x, 2 * w + key)
        tails.append((key, pk, w + z_off))
        return z_off

    if g == 0:
        events["high key"] += 1
        step_pairs = [(act[2 * i], act[2 * i + 1]) for i in range(m)]
        pos_steps = [st for st in step_pairs if loss[st[0]] > 0]
        zero_steps = [st for st in step_pairs if loss[st[0]] == 0]
        if d == 2:
            key = y
            for pj, pk in pos_steps:
                key = step_d12(key, pj, pk, P + 1)
            pairs[1] = (w + 2, 2 * w + key)
        else:
            assert not pos_steps
        if n_after > 0:
            placed = 0
            for x in range(P + 1, w - d + 2):
                if x not in used:
                    used.add(x)
                    if x >= y:
                        singles.extend((x, w + x + 1, 2 * w + x + 1))
                    else:
                        singles.extend((x, w + x, 2 * w + x))
                    placed += 1
                    if placed == n_after:
                        break
            assert placed == n_after
        avail_below = [x for x in range(P + 1, min(y, w - d + 2)) if x not in used]
        for (pj, pk), x in zip(zero_steps[: len(avail_below)], avail_below):
            used.add(x)
            pairs[pj] = (x, 2 * w + x)
            tails.append((x, pk, w + x))
        if len(zero_steps) > len(avail_below):
            key = pairs[1][1] - 2 * w
            for pj, pk in zero_steps[len(avail_below) :]:
                key = step_d12(key, pj, pk, P + 1)
            pairs[1] = (w + 2, 2 * w + key)
    else:
        guards = act[:g]
        step_pairs = [(act[g + 2 * i], act[g + 2 * i + 1]) for i in range(m)]
        pos_steps = [st for st in step_pairs if loss[st[0]] > 0]
        zero_steps = [st for st in step_pairs if loss[st[0]] == 0]
        k = len(pos_steps)
        keys = [Q + j + 1 for j in range(g)]
        K_floor = (w - e - g) // 2
        X = max(P, K_floor + Q)
        if k == 0:
            events["k=0"] += 1
        elif k <= g:
            if P <= K_floor + Q:
                events["k<=G front"] += 1
                for i in range(k):
                    pj, pk = pos_steps[i]
                    keys[i] = step_d12(keys[i], pj, pk, P + 1, X + i + 1)
            else:
                events["k<=G back"] += 1
                for i in range(k):
                    gj = g - k + i
                    pj, pk = pos_steps[i]
                    keys[gj] = step_d12(
                        keys[gj], pj, pk, P + 1, P + K_floor - k + i + 1
                    )
        elif use_g1_single:
            events["G=1 single"] += 1
            for pj, pk in pos_steps:
                keys[0] = step_d12(keys[0], pj, pk, P + 1)
        elif use_alt:
            events["alternating"] += 1
            for idx, (pj, pk) in enumerate(pos_steps):
                gj = idx % g
                keys[gj] = step_d12(keys[gj], pj, pk, P + 1)
        else:
            R = P + k - 1 - int(d == 1)
            S_act = loss_cost(
                w,
                [bp[i] for i in guards]
                + [bp[st[0]] for st in pos_steps]
                + [bp[st[1]] for st in pos_steps],
            )
            if R < w and S_act <= g * F(3 * (w - R), 5 * w + R):
                events["charging"] += 1
                paths = [[] for _ in range(g)]
                special = set()
                idx = 0
                for gj in range(g):
                    room = w - R - loss[guards[gj]]
                    while idx < k and loss[pos_steps[idx][0]] <= room:
                        room -= loss[pos_steps[idx][0]]
                        paths[gj].append(idx)
                        idx += 1
                    if idx < k and not paths[gj]:
                        paths[gj].append(idx)
                        special.add(gj)
                        idx += 1
                assert idx == k
                events["exceptional steps"] += len(special)
                for gj in sorted(range(g), key=lambda j: j not in special):
                    if gj in special:
                        pj, pk = pos_steps[paths[gj][0]]
                        keys[gj] = step_d12(keys[gj], pj, pk, P + 1, X + gj + 1)
                    else:
                        for si in paths[gj]:
                            pj, pk = pos_steps[si]
                            keys[gj] = step_d12(keys[gj], pj, pk, P + 1)
            else:
                events["batches"] += 1
                assert k <= 3 * g
                z_cur = X
                for batch in range(3):
                    if batch * g >= k:
                        break
                    if batch > 0:
                        z_cur += max(0, loss[pos_steps[batch * g][0]] - g)
                    for gj in range(g):
                        si = batch * g + gj
                        if si >= k:
                            break
                        pj, pk = pos_steps[si]
                        keys[gj] = step_d12(keys[gj], pj, pk, P + 1, z_cur + si + 1)
        if n_after > 0:
            placed = 0
            for x in range(P + 1, w - d + 2):
                if x not in used:
                    used.add(x)
                    if x >= y:
                        singles.extend((x, w + x + 1, 2 * w + x + 1))
                    else:
                        singles.extend((x, w + x, 2 * w + x))
                    placed += 1
                    if placed == n_after:
                        break
            assert placed == n_after
        avail_below = [x for x in range(P + 1, min(y, w - d + 2)) if x not in used]
        for (pj, pk), x in zip(zero_steps[: len(avail_below)], avail_below):
            used.add(x)
            pairs[pj] = (x, 2 * w + x)
            tails.append((x, pk, w + x))
        for pj, pk in zero_steps[len(avail_below) :]:
            gj = max(
                range(g),
                key=lambda j: (w - loss[guards[j]] + Q + j + 1 - keys[j], -keys[j]),
            )
            keys[gj] = step_d12(keys[gj], pj, pk, P + 1)
        for gj in range(g):
            pairs[guards[gj]] = (w + Q + gj + 1, 2 * w + keys[gj])

    for idx, (key, pk, day) in enumerate(sorted(tails), 1):
        v = d + L + z + idx
        assert key >= v
        pairs[pk] = (day, 3 * w + v)
    for x in range(P + 1, w - d + 2):
        if x not in used:
            if x >= y:
                paid.append((x, w + x + 1, 2 * w + x + 1))
            else:
                ordinary.append((x, w + x, 2 * w + x))
    assert len(paid) <= h and len(paid) + len(ordinary) == a and len(singles) == c
    return ordinary + paid + pairs + [(v,) for v in sorted(singles)]


def replay(w, e, bp, cs, h, events, restore_all=False):
    b, c = len(bp), len(cs)
    a = w - (2 * b + c - e) // 3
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


def is_true_core(w, e, bp, cs):
    b, c = len(bp), len(cs)
    a = w - (2 * b + c - e) // 3
    ds = [w] + [w + 1] * (a - 1) + bp + cs
    actual, _ = core(ds)
    return actual == [3] * a + [2] * b + [1] * c


def targets():
    events = Counter()
    # 1. Large-e H=2 moved-single cases (W=300, e=100, q=32)
    for u in (1, 2, 5, 20):
        w, e, b, c = 300, 100, 196, 98
        r = (2 * b + c - e) // 3
        a = w - r
        h = a - 1
        T = 3 * w + e
        Blow = [(T + i) // 2 for i in range(1, b + 1)]
        cs = [3 * w + 2] * c
        rem = F(1) - F(1, w) - F(h, w + 1) - sum(F(1, x) for x in cs)
        p = 0
        while p < b and F(p + 1, 2 * w - u) + F(b - p - 1, 2 * w + 2) <= rem:
            p += 1
        bp = sorted([max(Blow[i], 2 * w - u) for i in range(p)] + [2 * w + 2] * (b - p))
        replay(w, e, bp, cs, h, events, True)

    # 2. Large-e H=2 swapped-guard (q=0)
    for w, e in ((60, 18), (90, 28)):
        b, c = 2 * e - 4, 2
        a = w - (2 * b + c - e) // 3
        h = a - 1
        bp = [2 * w - 2] * min(b, 20) + [2 * w + 2] * max(0, b - 20)
        while F(1, w) + F(h, w + 1) + sum(F(1, x) for x in bp) + F(c, 3 * w + 2) > 1:
            bp[bp.index(2 * w - 2)] = 2 * w + 2
        bp.sort()
        replay(w, e, bp, [3 * w + 2] * c, h, events, True)

    # 3. H=1 with consecutive +1 stepping above y AND tight last single
    for w, e, c, tight in ((53, 21, 13, False), (98, 34, 1, False), (60, 10, 1, True)):
        b = 2 * e - 5
        a = w - (2 * b + c - e) // 3
        cs = [2 * w + 12] if tight else [3 * w + 2] * c
        bp = [2 * w + 2] * b
        used = sum(F(1, x) for x in bp + cs)
        r = w - a
        hmin = max(1, ceil((F(a, w) + used - 1) * w * (w + 1)))
        replay(w, e, bp, cs, hmin if not tight else a - 1, events, True)

    # 4. H=3 (G=1 charging failure) both q=0 and q>=1
    for w, e, c in ((60, 18, 3), (90, 26, 15)):
        b = 2 * e - 3
        a = w - (2 * b + c - e) // 3
        h = a - 1
        T = 3 * w + e
        Blow = [(T + i) // 2 for i in range(1, b + 1)]
        cs = [3 * w + 2] * c
        rem = F(1) - F(1, w) - F(h, w + 1) - sum(F(1, x) for x in cs)
        bp = [2 * w + 2] * b
        cur = sum(F(1, x) for x in bp)
        for i in range(b):
            lo = max(Blow[i], bp[i - 1] if i else 0, 2 * w - w // 10)
            if lo < bp[i] and cur + F(1, lo) - F(1, bp[i]) <= rem:
                cur += F(1, lo) - F(1, bp[i])
                bp[i] = lo
        bp.sort()
        replay(w, e, bp, cs, h, events, True)

    # 5. High-key G=0 with (L, z) in {(0,1), (1,0), (2,0)}
    for w, e, L_t, z_t, c, rest in (
        (60, 16, 1, 0, 6, True),
        (60, 16, 0, 1, 3, True),
        (25, 14, 2, 0, 13, False),
    ):
        b = 2 * e - 4 - 2 * L_t - 2 * z_t
        a = w - (2 * b + c - e) // 3
        Bmax = (6 * w + 2 * e - 2) // 3
        Cmax = 3 * w + e - 1
        bp = [2 * w + 2 + L_t] * (b - L_t) + [Bmax] * L_t
        cs = [3 * w + 2 + L_t] * (c - z_t) + [Cmax] * z_t
        replay(w, e, bp, cs, a - 1, events, rest)

    # 6. Alternation (L=z=0, G in {2, 3}) at large e/W (forcing S > G * mu)
    for w, e, g in ((120, 32, 2), (140, 38, 3)):
        b = 2 * e - 4 + g
        c = g - 1
        a = w - (2 * b + c - e) // 3
        h = a - 1
        T = 3 * w + e
        Blow = [(T + i) // 2 for i in range(1, b + 1)]
        cs = [3 * w + 2] * c
        bp = [2 * w + 2] * b
        rem = F(1) - F(1, w) - F(h, w + 1) - sum(F(1, x) for x in cs)
        cur = sum(F(1, x) for x in bp)
        for i in range(b):
            lo = max(Blow[i], bp[i - 1] if i else 0, 2 * w - w // 12)
            if lo < bp[i] and cur + F(1, lo) - F(1, bp[i]) <= rem:
                cur += F(1, lo) - F(1, bp[i])
                bp[i] = lo
        bp.sort()
        replay(w, e, bp, cs, h, events, True)

    # 7. Split singles with huge n (W=1000, e=320, G=10, c=318 -> n=102, n_after=102)
    w, e, g = 1000, 320, 10
    b = 2 * e - 4 + g
    c = 319
    while (2 * b + c - e) % 3 != 0:
        c -= 1
    a = w - (2 * b + c - e) // 3
    h = a - 1
    T = 3 * w + e
    Blow = [(T + i) // 2 for i in range(1, b + 1)]
    cs = [3 * w + 2] * c
    bp = [2 * w + 2] * b
    rem = F(1) - F(1, w) - F(h, w + 1) - sum(F(1, x) for x in cs)
    cur = sum(F(1, x) for x in bp)
    for i in range(b - 2):
        target = max(Blow[i], 2 * w - (300 if i < g + 1 else (90 if i < 3 * g + 1 else 1)))
        if target < bp[i] and cur + F(1, target) - F(1, bp[i]) <= rem:
            cur += F(1, target) - F(1, bp[i])
            bp[i] = target
    bp.sort()
    replay(w, e, bp, cs, h, events, True)

    # 8. d=1 with z_cap active (k<=G back) and d=1 charging, plus d=2 G=1 (L+z>0) single path
    w, e, b, c = 50, 13, 38, 12
    a = w - (2 * b + c - e) // 3
    Bmax = (6 * w + 2 * e - 2) // 3
    Cmax = 3 * w + e - 1
    bp = [2 * w - 2] * 3 + [Bmax] * (b - 3)
    cs = [Cmax] * c
    replay(w, e, bp, cs, 1, events, True)

    # 9. d=2 G=1 (L=1, z=0) charging failure -> G=1 single path
    w, e = 180, 61
    b = 2 * e - 5  # G=1 with L=1, z=0, d=2
    c = 1
    while (2 * b + c - e) % 3 != 0:
        c += 1
    a = w - (2 * b + c - e) // 3
    h = a - 1
    T = 3 * w + e
    Bmax = (2 * T - 2) // 3
    Blow = [(T + i) // 2 for i in range(1, b + 1)]
    cs = [3 * w + 2] * c
    bp = [2 * w + 2] * (b - 1) + [Bmax]
    rem = F(1) - F(1, w) - F(h, w + 1) - sum(F(1, x) for x in cs)
    cur = sum(F(1, x) for x in bp)
    for i in range(b - 3):
        lo = max(Blow[i], 2 * w - 20)
        if lo < bp[i] and cur + F(1, lo) - F(1, bp[i]) <= rem:
            cur += F(1, lo) - F(1, bp[i])
            bp[i] = lo
    bp.sort()
    replay(w, e, bp, cs, h, events, True)

    # 10. Short singles (n_minus > 0)
    w, e, b, c = 120, 30, 66, 24
    a = w - (2 * b + c - e) // 3
    Clow = [(2 * (3 * w + e + i) + 1) // 3 for i in range(1, c + 1)]
    cs = [max(Clow[i], 320) for i in range(c)]
    bp = [2 * w + 2] * b
    replay(w, e, bp, cs, a - 1, events, True)

    for req in (
        "H1",
        "H2",
        "H3",
        "H1 consecutive",
        "H2 moved single",
        "H2 swapped",
        "H3 moved single",
        "tight last single",
        "high key",
        "alternating",
        "charging",
        "split singles",
        "short singles",
        "d1",
        "d2",
        "d3",
    ):
        assert events[req], f"missing targeted event: {req}"
    print("targeted", dict(sorted(events.items())))


def samples(max_w, trials, stride):
    rng = Random(20261218)
    events = Counter()
    for _ in range(trials):
        w = rng.randint(17, max_w)
        e = rng.randint(4, (3 * w - 1) // 4)
        T = 3 * w + e
        cmode = rng.randint(0, 3)
        if cmode == 0:
            c = rng.randint(1, e - 1)
        elif cmode == 1:
            c = rng.randint(max(1, e - 4), e - 1)
        elif cmode == 2:
            c = rng.randint(1, min(e - 1, 4))
        else:
            c = e // 2
        bmode = rng.randint(0, 3)
        if bmode == 0:
            bs = [b for b in range(e + 1, 3 * e) if (2 * b + c - e) % 3 == 0]
        elif bmode == 1:
            bs = [
                b
                for b in range(max(e + 1, 2 * e - 8), min(3 * e - 1, 2 * e + 6) + 1)
                if (2 * b + c - e) % 3 == 0
            ]
        elif bmode == 2:
            bs = [
                b
                for b in range(max(e + 1, 3 * e - 10), 3 * e)
                if (2 * b + c - e) % 3 == 0
            ]
        else:
            bs = [
                b
                for b in range(e + 1, min(3 * e, e + 10))
                if (2 * b + c - e) % 3 == 0
            ]
        if not bs:
            continue
        b = rng.choice(bs)
        r = (2 * b + c - e) // 3
        a = w - r
        if (
            a < 2
            or b + c >= 3 * a
            or 2 * (b + c) > T - 2
            or a + b + c <= 30
            or 5 * a <= 2 * w
        ):
            continue
        Bmax = (2 * T - 2) // 3
        Cmax = T - 1
        if T + b - 1 > 2 * Bmax or 2 * (T + c) - 1 > 3 * Cmax:
            continue
        Gmin = b / Bmax + c / Cmax
        hmin = max(1, ceil((a / w + Gmin - 1 - 1e-12) * w * (w + 1)))
        hmax = min(a - 1, floor((a / w - 2 / 5 - 1e-12) * w * (w + 1)))
        if hmin > hmax:
            continue
        h = rng.choice([hmin, hmax, hmax, rng.randint(hmin, hmax)])
        rem_dens = 1.0 - (a - h) / w - h / (w + 1)
        if rem_dens < Gmin:
            continue
        Blow = [(T + i) // 2 for i in range(1, b + 1)]
        Clow = [(2 * (T + i) + 1) // 3 for i in range(1, c + 1)]
        bp = [Bmax] * b
        cs = [Cmax] * c
        mode = rng.randint(0, 6)
        cur = Gmin
        if mode == 1:
            for i in range(b):
                lo = Blow[i] if i == 0 else max(Blow[i], bp[i - 1])
                if cur + 1 / lo - 1 / Bmax <= rem_dens:
                    cur += 1 / lo - 1 / Bmax
                    bp[i] = lo
                else:
                    avail = rem_dens - cur + 1 / Bmax
                    if avail > 0:
                        x = ceil(1.0 / avail)
                        if lo <= x < Bmax:
                            cur += 1 / x - 1 / Bmax
                            bp[i] = x
                    break
        elif mode == 2:
            lo_t, hi_t = Blow[0], Bmax
            while lo_t < hi_t:
                mid = (lo_t + hi_t) // 2
                if sum(1 / max(Blow[i], mid) for i in range(b)) + c / Cmax <= rem_dens:
                    hi_t = mid
                else:
                    lo_t = mid + 1
            bp = [max(Blow[i], lo_t) for i in range(b)]
        elif mode == 3:
            bp = [min(Bmax, max(Blow[i], 2 * w + 2)) for i in range(b)]
            cs = [min(Cmax, max(Clow[i], 3 * w + 2)) for i in range(c)]
            cur = sum(1 / x for x in bp) + sum(1 / x for x in cs)
            if cur > rem_dens:
                continue
            for i in range(b):
                lo = Blow[i] if i == 0 else max(Blow[i], bp[i - 1])
                if lo < bp[i] and cur + 1 / lo - 1 / bp[i] <= rem_dens:
                    cur += 1 / lo - 1 / bp[i]
                    bp[i] = lo
        elif mode == 4:
            bp = [min(Bmax, max(Blow[i], 2 * w + 2)) for i in range(b)]
            cs = [min(Cmax, max(Clow[i], 3 * w + 2)) for i in range(c)]
            if rng.random() < 0.5:
                bp[-1] = Bmax
            else:
                cs[-1] = Cmax
            cur = sum(1 / x for x in bp) + sum(1 / x for x in cs)
            if cur > rem_dens:
                continue
            for i in range(b - 2):
                lo = Blow[i] if i == 0 else max(Blow[i], bp[i - 1])
                if lo < bp[i] and cur + 1 / lo - 1 / bp[i] <= rem_dens:
                    cur += 1 / lo - 1 / bp[i]
                    bp[i] = lo
        elif mode == 5:
            delta = rng.randint(1, max(1, (w - e) // 4))
            for i in range(b):
                val = max(Blow[i], 2 * w - delta)
                if val < Bmax and cur + 1 / val - 1 / Bmax <= rem_dens:
                    cur += 1 / val - 1 / Bmax
                    bp[i] = val
                else:
                    break
        elif mode == 6:
            for i in range(c):
                lo = Clow[i] if i == 0 else max(Clow[i], cs[i - 1])
                if cur + 1 / lo - 1 / Cmax <= rem_dens:
                    cur += 1 / lo - 1 / Cmax
                    cs[i] = lo
                else:
                    break
            for i in range(b):
                lo = Blow[i] if i == 0 else max(Blow[i], bp[i - 1])
                if cur + 1 / lo - 1 / Bmax <= rem_dens:
                    cur += 1 / lo - 1 / Bmax
                    bp[i] = lo
                else:
                    break
        bp.sort()
        cs.sort()
        if (
            F(a - h, w)
            + F(h, w + 1)
            + sum(F(1, x) for x in bp)
            + sum(F(1, x) for x in cs)
            > 1
        ):
            continue
        do_restore = (events["calendars"] % stride == 0) and is_true_core(w, e, bp, cs)
        replay(w, e, bp, cs, h, events, do_restore)
    print("seeded", dict(sorted(events.items())))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=120)
    parser.add_argument("--trials", type=int, default=400)
    parser.add_argument("--stride", type=int, default=100)
    args = parser.parse_args()
    if not __debug__ or args.width < 17 or args.stride <= 0:
        parser.error("enable assertions, width >= 17, stride > 0")
    targets()
    samples(args.width, args.trials, args.stride)
