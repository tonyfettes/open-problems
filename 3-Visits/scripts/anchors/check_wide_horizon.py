#!/usr/bin/env python3
"""Exact calendars and restorations for wide_horizon.md. Run from repo root with Python 3.10+."""

import argparse
from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate
import math
from random import Random

from check_second_visit_exchange import core, restore

LAM = F(1, 100)       # 0.01
DELTA = F(19, 1000)   # 0.019
THETA = F(17, 2000)   # 0.0085
F0 = F(3, 10)         # 0.30


def f_cost(x):
    return x / (2.0 - x)


def fast_mixed_horizon(deadlines):
    """Exact fixed-point computation of T and retained visit demands (O(distinct deadlines))."""
    hist = Counter(deadlines)
    t = 3 * len(deadlines)
    while True:
        nxt = 0
        for d, cnt in hist.items():
            nxt += cnt * ((d < t) + (3 * d <= 2 * t - 2) + (2 * d <= t - 2))
        if nxt == t:
            break
        assert nxt < t
        t = nxt
    demands = [(d < t) + (3 * d <= 2 * t - 2) + (2 * d <= t - 2) for d in deadlines]
    assert sum(demands) == t
    return t, demands


def check_density(deadlines):
    hist = Counter(deadlines)
    tot = F()
    for d, cnt in hist.items():
        tot += F(cnt, d)
    assert tot <= 1, f"density {float(tot)} > 1"
    return tot


def audit_mixed(cal, demands, deadlines):
    """Exact day-by-day audit of a mixed calendar of length T = sum(demands)."""
    n = len(deadlines)
    assert len(cal) == sum(demands), f"calendar len {len(cal)} != {sum(demands)}"
    prev = [0] * n
    seen = [0] * n
    for day1, tid in enumerate(cal, 1):
        assert 0 <= tid < n, f"bad task id {tid} on day {day1}"
        d = deadlines[tid]
        p = prev[tid]
        assert day1 - p <= d, f"task {tid} (d={d}) gap {day1 - p} > {d} (prev={p}, day={day1})"
        prev[tid] = day1
        seen[tid] += 1
    assert seen == demands, "visit count mismatch"


def restore_and_audit(deadlines, cal, demands):
    """Full three-visit restoration and audit via check_second_visit_exchange."""
    counts, tail = core(deadlines)
    assert counts == demands
    rows = [[] for _ in deadlines]
    for day1, tid in enumerate(cal, 1):
        rows[tid].append(day1)
    restore(deadlines, list(map(tuple, rows)), tail, Counter())


# ----------------------------------------------------------------------
# Core building blocks
# ----------------------------------------------------------------------

def cumulative_insert(items):
    """Three permutations realizing allowances on both transitions via cumulative_rows.md."""
    pos = [(b, lid) for lid, b in items if b >= 0]
    neg = [(-b, lid) for lid, b in items if b < 0]
    if not neg:
        order = [lid for _, lid in pos]
        return list(order), list(order), list(order)

    pos.sort(key=lambda x: -x[0])
    neg.sort(key=lambda x: -x[0])
    M = len(pos)
    Q = neg[0][0]
    caps = list(accumulate((b for b, _ in pos), initial=0))
    assert M >= 2 * Q and pos[2 * Q - 1][0] > 0, f"need >= {2*Q} positive caps"
    target = caps[2 * Q - 1] - Q + 1
    cuts = []
    for q, lid in neg:
        target += q
        v = bisect_left(caps, target)
        assert 2 * Q <= v <= M, f"cumulative insert overflow: target={target} > {caps[M]}"
        cuts.append((v, q, lid))

    rows = []
    for a in range(3):
        buckets = [[] for _ in range(M + 1)]
        for e_i, q_i, lid in cuts:
            ins = e_i - a * q_i
            assert 0 <= ins <= M
            buckets[ins].append(lid)
        row = list(buckets[0])
        for j in range(1, M + 1):
            row.append(pos[j - 1][1])
            row.extend(buckets[j])
        rows.append(row)
    return rows[0], rows[1], rows[2]


def cumulative_insert_virtual_guarded(ord_items, virt_items, g_left, g_right):
    """Section 3: virtual-guarded cumulative insertion keeping all virtual row-2 indices in [g_left, N-1-g_right]."""
    if not virt_items:
        return cumulative_insert(ord_items)

    pos_ord = [(b, lid) for lid, b in ord_items if b >= 0]
    neg_ord = [(-b, lid) for lid, b in ord_items if b < 0]
    pos_virt = [(b, lid) for lid, b in virt_items if b >= 0]
    neg_virt = [(-b, lid) for lid, b in virt_items if b < 0]
    pos_ord.sort(key=lambda x: -x[0])

    if not neg_ord and not neg_virt:
        assert len(pos_ord) >= g_left + g_right
        order = (
            [lid for _, lid in pos_ord[:g_left]]
            + [lid for _, lid in pos_virt]
            + [lid for _, lid in pos_ord[g_left:]]
        )
        return list(order), list(order), list(order)

    assert len(pos_ord) > g_right
    right_ord = [lid for _, lid in pos_ord[len(pos_ord) - g_right:]] if g_right > 0 else []
    work_pos = pos_ord[:len(pos_ord) - g_right] if g_right > 0 else pos_ord
    mid_virt = [lid for _, lid in pos_virt]

    neg = neg_ord + neg_virt
    neg.sort(key=lambda x: -x[0])
    Q = neg[0][0]
    Q_virt = max((q for q, _ in neg_virt), default=0)
    M = len(work_pos)
    caps = list(accumulate((b for b, _ in work_pos), initial=0))
    init_idx = max(2 * Q, g_left + Q_virt)
    assert M >= init_idx and work_pos[init_idx - 1][0] > 0, (
        f"need >= {init_idx} positive caps (M={M}, Q={Q}, g_left={g_left}, Q_virt={Q_virt})"
    )
    target = caps[init_idx - 1] - Q + 1
    cuts = []
    for q, lid in neg:
        target += q
        v = bisect_left(caps, target)
        assert init_idx <= v <= M, f"virtual-guarded overflow: target={target} > {caps[M]}"
        cuts.append((v, q, lid))

    rows = []
    for a in range(3):
        buckets = [[] for _ in range(M + 1)]
        for e_i, q_i, lid in cuts:
            ins = e_i - a * q_i
            assert 0 <= ins <= M
            buckets[ins].append(lid)
        row = list(buckets[0])
        for j in range(1, M + 1):
            row.append(work_pos[j - 1][1])
            row.extend(buckets[j])
        row.extend(mid_virt)
        row.extend(right_ord)
        rows.append(row)

    N = len(rows[1])
    vset = {lid for lid, _ in virt_items}
    for idx, lid in enumerate(rows[1]):
        if lid in vset:
            assert g_left <= idx <= N - 1 - g_right
    return rows[0], rows[1], rows[2]


def select_subset_with_target(items, size, target_sum, stop_if_all_ge=None):
    """Select `size` items starting from smallest and swapping upward until sum >= target_sum or all >= stop_if_all_ge."""
    if size == 0:
        return [], list(items)
    ordered = sorted(items, key=lambda x: x[1])
    assert size <= len(ordered)
    inside = list(ordered[:size])
    outside = list(ordered[size:])
    cur = sum(v for _, v in inside)
    i, j = 0, len(outside) - 1
    while i < size and j >= 0:
        if cur >= target_sum:
            break
        if stop_if_all_ge is not None and inside[i][1] >= stop_if_all_ge:
            break
        if outside[j][1] <= inside[i][1]:
            break
        cur += outside[j][1] - inside[i][1]
        inside[i], outside[j] = outside[j], inside[i]
        i += 1
        j -= 1
    return inside, outside


def pack_paths(middle_pairs, W):
    """Section 1 greedy path packing on middle pairs."""
    l = len(middle_pairs)
    alphas = sorted([(tid, B, max(0.0, 2.0 - B / W)) for tid, B in middle_pairs], key=lambda x: x[1])
    F_path = sum(f_cost(a) for _, _, a in alphas)
    delta_f = float(DELTA)
    for G in range(l % 2, l + 1, 2):
        guards = alphas[:G]
        rem = alphas[G:]
        P = len(rem) // 2
        steps = [(rem[2 * i], rem[2 * i + 1]) for i in range(P)]
        paths = [[] for _ in range(G)]
        idx = 0
        for j in range(G):
            if idx >= P:
                break
            g_a = guards[j][2]
            if g_a + steps[idx][0][2] > 1.0 - delta_f + 1e-15:
                continue
            cur = g_a + steps[idx][0][2]
            paths[j].append(steps[idx])
            idx += 1
            while idx < P and cur + steps[idx][1][2] <= 1.0 - delta_f + 1e-15:
                cur += steps[idx][1][2]
                paths[j].append(steps[idx])
                idx += 1
        if idx == P:
            return G, guards, paths, F_path
    raise AssertionError("path packing failed")


def insert_step_slots(r1, r2, r3, step_specs, p_shift, ell_info=None, bonus_cut=None):
    """Section 3: insert step slots at (c1, c1 + p_shift, c1 + 2*p_shift)."""
    if ell_info is not None:
        M1, ell1, ell2, ell3 = ell_info
        left_specs = [(c1, sid) for c1, sid in step_specs if c1 + 2 * p_shift <= M1]
        right_specs = [(c1 - M1, sid) for c1, sid in step_specs if c1 >= M1]
        assert len(left_specs) + len(right_specs) == len(step_specs)
        l1, l2, l3 = insert_step_slots(r1[:M1], r2[:M1], r3[:M1], left_specs, p_shift)
        rr1, rr2, rr3 = insert_step_slots(r1[M1:], r2[M1:], r3[M1:], right_specs, p_shift)
        return l1 + ell1 + rr1, l2 + ell2 + rr2, l3 + ell3 + rr3

    M_old = len(r1)
    ordered = sorted(enumerate(step_specs), key=lambda x: (x[1][0], x[0]))
    b1 = [[] for _ in range(M_old + 1)]
    b2 = [[] for _ in range(M_old + 1)]
    b3 = [[] for _ in range(M_old + 1)]
    for _, (c1, sid) in ordered:
        assert 0 <= c1 and c1 + 2 * p_shift <= M_old
        b1[c1].append(sid)
        b2[c1 + p_shift].append(sid)
        b3[c1 + 2 * p_shift].append(sid)

    def build(base, buckets, extra=None):
        out = []
        for idx in range(M_old + 1):
            out.extend(buckets[idx])
            if extra is not None and idx == extra[0]:
                out.extend(extra[1])
            if idx < M_old:
                out.append(base[idx])
        return out

    e2 = (bonus_cut[0], bonus_cut[1]) if bonus_cut is not None else None
    e3 = (bonus_cut[0], bonus_cut[2]) if bonus_cut is not None else None
    return build(r1, b1), build(r2, b2, e2), build(r3, b3, e3)


def place_paths(T, w, open1_len, r1, r2, r3, guards, paths, p_shift,
                ell_info=None, ell_M1_hi=None, bonus_cut=None, moved_key_guards=None):
    M_old = len(r1)
    P_total = sum(len(pt) for pt in paths)
    J_cut = bonus_cut[0] if bonus_cut is not None else None
    if moved_key_guards is None:
        moved_key_guards = set()
    step_specs = []
    for j, pt in enumerate(paths):
        prev_c1 = None
        for s_idx, (st_A, st_a) in enumerate(pt):
            B_A, B_a = st_A[1], st_a[1]
            lb_A = T - open1_len - w - p_shift - B_A
            if s_idx == 0:
                lb_a = (J_cut + max(0, 2 * w + 2 - B_a)) if j in moved_key_guards else max(0, 2 * w - B_a)
                c1 = max(0, lb_A, lb_a)
            else:
                c1 = max(lb_A, prev_c1 + max(0, 2 * w + 2 * p_shift - B_a) + 1)
            if ell_info is not None:
                M1_lo = ell_M1_hi - P_total - 2 * p_shift
                if M1_lo < c1 < ell_M1_hi:
                    c1 = ell_M1_hi
            assert c1 + 2 * p_shift <= M_old
            step_specs.append((c1, ("STEP", j, s_idx)))
            prev_c1 = c1
    return insert_step_slots(r1, r2, r3, step_specs, p_shift, ell_info=ell_info, bonus_cut=bonus_cut)


def finalize_paths(open1, act1, term1, open2, act2, term2, open3, act3, term3, guards, paths, tail_extra):
    row1 = list(open1) + list(act1) + list(term1)
    row2 = list(open2) + list(act2) + list(term2)
    row3 = list(open3) + list(act3) + list(term3)
    tail = list(tail_extra)
    s1, s2, s3, km = {}, {}, {}, {}
    for j, pt in enumerate(paths):
        g_tid = guards[j][0]
        if not pt:
            km[("KEY", j)] = g_tid
        else:
            km[("KEY", j)] = pt[0][1][0]
            m = len(pt)
            for i in range(m):
                A_tid, a_tid = pt[i][0][0], pt[i][1][0]
                s1[("STEP", j, i)] = a_tid
                s2[("STEP", j, i)] = A_tid
                tail.append(A_tid)
                s3[("STEP", j, i)] = pt[i + 1][1][0] if i + 1 < m else g_tid
    for idx, x in enumerate(row1):
        if isinstance(x, tuple):
            row1[idx] = s1[x]
    for idx, x in enumerate(row2):
        if isinstance(x, tuple):
            row2[idx] = s2[x]
    for idx, x in enumerate(row3):
        if isinstance(x, tuple):
            row3[idx] = km[x] if x[0] == "KEY" else s3[x]
    return row1 + row2 + row3 + tail


def build_special_blocks(ord_items, blocks):
    """Section 7: disjoint half-width blocks with reduced ordinary allowances."""
    reduced = [(lid, b - 1) for lid, b in ord_items]
    r1, r2, r3 = cumulative_insert(reduced)
    out1, out2, out3 = [], [], []
    pos = 0
    for X_tid, Y_tid, q in blocks:
        out1.extend(r1[pos:pos + 2 * q]); out1.append(X_tid)
        out2.extend(r2[pos:pos + q]); out2.append(Y_tid); out2.extend(r2[pos + q:pos + 2 * q])
        out3.append(X_tid); out3.extend(r3[pos:pos + 2 * q])
        pos += 2 * q
    return out1, out2, out3


def expand_virt(row, virt_map, which):
    return [virt_map[x][which] if isinstance(x, tuple) and x[0] == "VIRT" else x for x in row]


# ----------------------------------------------------------------------
# Main constructor (Sections 1-7)
# ----------------------------------------------------------------------

def find_best_k(deadlines, ord_triples, N_list, singles, virt_pairs, h, r):
    best_k, best_type = 0, 0
    k = 1
    while True:
        z = 3 * k - r
        passed = 0
        if len(ord_triples) >= 3 * k and deadlines[ord_triples[-3 * k]] >= h + 2 * k:
            passed = 1
        elif z > 0 and len(N_list) >= 3 * z and 2 * deadlines[N_list[-3 * z]] >= 3 * h + 4 * k:
            passed = 2
        elif z > 0 and len(singles) >= 3 * z and deadlines[singles[-3 * z]] >= 3 * h:
            passed = 3
        elif len(virt_pairs) >= 6 * k and deadlines[virt_pairs[-6 * k]] >= 2 * h + 4 * k:
            passed = 4
        if passed:
            best_k, best_type = k, passed
            k += 1
        else:
            break
    return best_k, best_type


def build_long_triples(deadlines, W, T, triples, pairs, singles):
    e = T - 3 * W
    triples = sorted(triples, key=lambda i: deadlines[i])
    pairs = sorted(pairs, key=lambda i: deadlines[i])
    singles = sorted(singles, key=lambda i: deadlines[i])
    qual = triples[-e:]
    rest_t = triples[:-e]
    I = len(pairs) + e
    c = len(singles)
    s = max(I - c, 0) // 3
    L = max(c - I, 0) // 3
    open1 = [t for t in rest_t[:s] for _ in range(3)] + singles[:c - 2 * L]
    stay = rest_t[s:]
    I_list = pairs + qual
    r1 = open1 + stay
    r2 = singles[c - 2 * L:c - L] + I_list + stay
    r3 = singles[c - L:] + I_list + stay
    assert len(r1) == len(r2) == len(r3) == W
    return r1 + r2 + r3 + qual


def construct_calendar(deadlines, events):
    """Construct an exact mixed calendar for wide_horizon.md."""
    deadlines = sorted(deadlines)
    W = deadlines[0]
    T, demands = fast_mixed_horizon(deadlines)
    e = T - 3 * W
    assert e >= 5
    triples = [i for i, d in enumerate(demands) if d == 3]
    pairs = [i for i, d in enumerate(demands) if d == 2]
    singles = [i for i, d in enumerate(demands) if d == 1]
    a = len(triples)
    p_plus = max(W - a, 0)
    F_cnt = e + p_plus
    assert W >= 30000 * e + 18000 * p_plus

    long_thr = W + 4 * F_cnt
    long_triples = [i for i in triples if deadlines[i] >= long_thr]
    ord_triples = [i for i in triples if deadlines[i] < long_thr]
    d = len(long_triples)
    if d >= e:
        events["long triples"] += 1
        return build_long_triples(deadlines, W, T, triples, pairs, singles), T, demands

    N_pairs, middle_pairs, virt_pairs = [], [], []
    for i in pairs:
        B = deadlines[i]
        if 100 * B <= 151 * W:
            N_pairs.append(i)
        elif 2000 * B > 3983 * W:
            virt_pairs.append(i)
        else:
            middle_pairs.append(i)
    for lst in (N_pairs, middle_pairs, virt_pairs, singles, ord_triples, long_triples):
        lst.sort(key=lambda i: deadlines[i])
    if len(virt_pairs) % 2 == 1:
        middle_pairs.append(virt_pairs.pop(0))

    V = len(virt_pairs) // 2
    N_list = sorted(long_triples + N_pairs, key=lambda i: deadlines[i])
    G, guards, paths, F_path = pack_paths([(i, deadlines[i]) for i in middle_pairs], W)
    P = sum(len(pt) for pt in paths)

    main_len = T - d - V - P
    h = (main_len + 2) // 3
    r = 3 * h - main_len

    # Section 7: (r, G) = (2, 2) with F_path < 3/10
    if r == 2 and G == 2 and F_path < float(F0):
        events["r2 G2 conv"] += 1
        cal = solve_r2_G2_conv(
            deadlines, W, T, e, F_cnt, ord_triples, long_triples,
            N_list, middle_pairs, virt_pairs, singles, h, events
        )
        return cal, T, demands

    # Section 4: positive k
    k, test_type = find_best_k(deadlines, ord_triples, N_list, singles, virt_pairs, h, r)
    if k >= 1:
        events[f"test {test_type}"] += 1
        cal = solve_positive_k(
            deadlines, W, T, e, F_cnt, ord_triples, long_triples, N_list,
            guards, paths, virt_pairs, singles, h, r, k, test_type, weaker=False
        )
        return cal, T, demands

    # Section 4: weaker ordinary endpoint at k = 1
    z0 = 3 - r
    if r >= 1 and len(ord_triples) >= z0 and all(
        deadlines[ord_triples[-z0 + idx]] >= h + idx for idx in range(z0)
    ):
        events[f"weaker r={r}"] += 1
        cal = solve_positive_k(
            deadlines, W, T, e, F_cnt, ord_triples, long_triples, N_list,
            guards, paths, virt_pairs, singles, h, r, 1, 1, weaker=True
        )
        return cal, T, demands

    assert r in (0, 1)
    # Section 6: r = 1
    if r == 1:
        if P + V > 0:
            if P > 0:
                events["breakup step"] += 1
                for j in range(G):
                    if paths[j]:
                        st = paths[j].pop(0)
                        guards.extend([st[0], st[1]])
                        paths.extend([[], []])
                        G += 2
                        P -= 1
                        break
            else:
                events["breakup virtual"] += 1
                u1, u2 = virt_pairs.pop(0), virt_pairs.pop(0)
                guards.extend([
                    (u1, deadlines[u1], max(0.0, 2.0 - deadlines[u1] / W)),
                    (u2, deadlines[u2], max(0.0, 2.0 - deadlines[u2] / W)),
                ])
                paths.extend([[], []])
                G += 2
                V -= 1
            r = 0
        else:
            events["r1 chain"] += 1
            cal = solve_r1_chain(
                deadlines, W, T, ord_triples, long_triples, N_list, guards, singles, h, events
            )
            return cal, T, demands

    # Section 5: k = 0, r = 0
    cal = solve_k0_r0(
        deadlines, W, T, e, F_cnt, ord_triples, long_triples, N_list,
        guards, paths, F_path, virt_pairs, singles, h, events
    )
    return cal, T, demands


def solve_positive_k(
    deadlines, W, T, e, F_cnt, ord_triples, long_triples, N_list,
    guards, paths, virt_pairs, singles, h, r, k, test_type, weaker=False
):
    w = h - k
    z = 3 * k - r
    P = sum(len(pt) for pt in paths)
    G = len(guards)
    rem_ord, rem_N, rem_s, rem_vp = list(ord_triples), list(N_list), list(singles), list(virt_pairs)
    term1, term2, term3 = [], [], []
    tail_extra = list(long_triples)
    ell_lists = None

    if test_type == 1:
        sel = rem_ord[-z:]; del rem_ord[-z:]
        term1, term2, term3 = list(sel), list(sel), list(sel)
    elif test_type == 2:
        sel = rem_N[-3 * z:]; del rem_N[-3 * z:]
        ell1, ell2, ell3 = [], [], []
        for i in range(z):
            x1, x2, x3 = sel[3 * i], sel[3 * i + 1], sel[3 * i + 2]
            ell1.append(x1); term2.append(x1)
            term1.append(x2); ell3.append(x2)
            ell2.append(x3); term3.append(x3)
        ell_lists = (ell1, ell2, ell3)
    elif test_type == 3:
        sel = rem_s[-3 * z:]; del rem_s[-3 * z:]
        term1, term2, term3 = sel[:z], sel[z:2 * z], sel[2 * z:3 * z]
    elif test_type == 4:
        sel = rem_vp[-2 * z:]; del rem_vp[-2 * z:]
        for i in range(z):
            Y_t, X_t = sel[i], sel[z + i]
            term1.append(X_t); term2.append(Y_t); term3.append(X_t)
            tail_extra.append(Y_t)

    cap_clip = 1 if weaker else (2 * k + 1)
    p_shift = 2 if weaker else (3 * k + 1)
    V_rem = len(rem_vp) // 2
    virt_labels = []
    for i in range(V_rem):
        Y_t, X_t = rem_vp[i], rem_vp[V_rem + i]
        allow = min((deadlines[X_t] - 2 * h) // 2, cap_clip) + k
        virt_labels.append((("VIRT", i), X_t, Y_t, allow))
        tail_extra.append(Y_t)

    I_r2 = list(rem_N) + [guards[j][0] for j in range(G)]
    I_r3 = list(rem_N) + [("KEY", j) for j in range(G)]
    I_cnt, c_p = len(I_r2), len(rem_s)
    s_ret = max(I_cnt + z - c_p, 0) // 3
    L_cnt = max(c_p - I_cnt - z, 0) // 3
    open1 = [t for t in rem_ord[:s_ret] for _ in range(3)] + rem_s[:c_p - 2 * L_cnt]
    rem_ord = rem_ord[s_ret:]
    open2 = rem_s[c_p - 2 * L_cnt:c_p - L_cnt] + I_r2
    open3 = rem_s[c_p - L_cnt:] + I_r3

    Q_ord = max(w - W, 0)
    ord_items = [(tid, min(deadlines[tid] - h, cap_clip) + k) for tid in rem_ord]
    virt_items = [(vid, allow) for vid, _, _, allow in virt_labels]
    virt_map = {vid: (X_t, Y_t) for vid, X_t, Y_t, _ in virt_labels}
    open1_len = len(open1)
    min_BY = min((deadlines[Y_t] for _, _, Y_t, _ in virt_labels), default=2 * W)
    g_left = max(0, T - open1_len - w - min_BY + 1) if virt_labels else 0
    g_right = max(Q_ord, (2 * w - min_BY + 1) if virt_labels else 0)

    if ell_lists is None:
        if virt_labels:
            r1, r2, r3 = cumulative_insert_virtual_guarded(ord_items, virt_items, g_left, g_right)
        elif Q_ord > 0:
            pos_o = sorted([(b, lid) for lid, b in ord_items if b >= 0])
            stat_r = [lid for _, lid in pos_o[:Q_ord]]
            sset = set(stat_r)
            r1, r2, r3 = cumulative_insert([it for it in ord_items if it[0] not in sset])
            r1, r2, r3 = r1 + stat_r, r2 + stat_r, r3 + stat_r
        else:
            r1, r2, r3 = cumulative_insert(ord_items)
        ell_info = None
    else:
        M_tot = len(ord_items) + len(virt_items)
        M1_hi = h // 2 - open1_len
        M1_lo = M1_hi - P - 2 * p_shift
        P_left = 0
        for pt in paths:
            prev_c1 = None
            for s_idx, (st_A, st_a) in enumerate(pt):
                B_A, B_a = st_A[1], st_a[1]
                lb_A = T - open1_len - w - p_shift - B_A
                c1 = max(0, lb_A, 2 * w - B_a) if s_idx == 0 else max(lb_A, prev_c1 + max(0, 2 * w + 2 * p_shift - B_a) + 1)
                if M1_lo < c1 < M1_hi:
                    c1 = M1_hi
                if c1 <= M1_lo:
                    P_left += 1
                prev_c1 = c1
        M1 = M1_hi - P_left
        M2 = M_tot - M1
        pos_o = sorted([(b, lid) for lid, b in ord_items if b >= 0])
        stat_r = [lid for _, lid in pos_o[:Q_ord]]
        sset = set(stat_r)
        free_o = [it for it in ord_items if it[0] not in sset]
        target_r = 2 * max(Q_ord, 1) * p_shift + Q_ord + p_shift + 10
        r_ord, l_ord = select_subset_with_target(free_o, M2 - Q_ord, target_r, stop_if_all_ge=0)
        lr1, lr2, lr3 = cumulative_insert_virtual_guarded(l_ord, virt_items, g_left, 0)
        rr1, rr2, rr3 = cumulative_insert(r_ord)
        r1 = lr1 + rr1 + stat_r
        r2 = lr2 + rr2 + stat_r
        r3 = lr3 + rr3 + stat_r
        ell_info = (M1, ell_lists[0], ell_lists[1], ell_lists[2])

    r1 = expand_virt(r1, virt_map, 0)
    r2 = expand_virt(r2, virt_map, 1)
    r3 = expand_virt(r3, virt_map, 0)
    act1, act2, act3 = place_paths(
        T, w, open1_len, r1, r2, r3, guards, paths, p_shift,
        ell_info=ell_info, ell_M1_hi=(h // 2 - open1_len if ell_info is not None else None)
    )
    return finalize_paths(open1, act1, term1, open2, act2, term2, open3, act3, term3, guards, paths, tail_extra)


def solve_r1_chain(deadlines, W, T, ord_triples, long_triples, N_list, guards, singles, h, events):
    N_all = sorted(list(N_list) + [g[0] for g in guards], key=lambda i: deadlines[i])
    singles = sorted(singles, key=lambda i: deadlines[i])
    long_set = set(long_triples)
    tail_extra = list(long_triples)
    if N_all:
        Z = N_all.pop()
        Z_pair, Z_real = (Z, Z), True
    else:
        Z_pair, Z_real = (singles[-2], singles[-1]), False
        singles = singles[:-2]
        events["r1 chain singles"] += 1

    I_cnt, c_cnt = len(N_all), len(singles)
    s_ret = max(I_cnt - c_cnt, 0) // 3
    L_cnt = max(c_cnt - I_cnt, 0) // 3
    exact_ord = [i for i in ord_triples if deadlines[i] == h]
    short_ord = sorted([i for i in ord_triples if deadlines[i] < h], key=lambda i: deadlines[i])
    retired, rem_exact = exact_ord[:s_ret], exact_ord[s_ret:]
    singles_after = (Z_real and 100 * deadlines[Z] < 115 * h and I_cnt == 0)
    if singles_after:
        events["r1 chain late singles"] += 1
        open1, open2, open3 = [], [], []
    else:
        open1 = [t for t in retired for _ in range(3)] + singles[:c_cnt - 2 * L_cnt]
        open2 = singles[c_cnt - 2 * L_cnt:c_cnt - L_cnt] + N_all
        open3 = singles[c_cnt - L_cnt:] + N_all

    M_act = len(short_ord) + len(rem_exact) + 1
    row1, row2, row3 = [None] * M_act, [None] * M_act, [None] * M_act
    if not short_ord:
        if Z_real:
            row1[0], row2[0] = Z, Z
            if Z in long_set:
                row3[0] = Z; tail_extra.remove(Z)
        else:
            row1[0], row2[0] = Z_pair[0], Z_pair[1]
        for idx, tid in enumerate(rem_exact, 1):
            row1[idx] = row2[idx] = row3[idx] = tid
        cut = 1
    else:
        pos_list = list(accumulate((h - deadlines[t] for t in short_ord), initial=0))
        r1_seq = [short_ord[0]] + short_ord
        r2_seq = short_ord + [Z_pair[0]]
        r3_seq = short_ord[1:] + [Z_pair[1], None]
        for idx, p in enumerate(pos_list):
            row1[p], row2[p], row3[p] = r1_seq[idx], r2_seq[idx], r3_seq[idx]
        ex = iter(rem_exact)
        for p in range(M_act):
            if row1[p] is None:
                row1[p] = row2[p] = row3[p] = next(ex)
        cut = pos_list[-1] + 1

    if singles_after:
        ks = c_cnt // 3
        row1[cut:cut] = singles[:ks]
        row2[cut:cut] = singles[ks:2 * ks]
        row3[cut:cut] = singles[2 * ks:]
    return open1 + row1 + open2 + row2 + open3 + [x for x in row3 if x is not None] + tail_extra


def solve_section9(deadlines, W, T, ord_triples, slow_pairs, extra_blocks, h, extra_single=None, events=None):
    if events is not None:
        events["section 9"] += 1
    ord_triples = sorted(ord_triples, key=lambda i: deadlines[i])
    slow_pairs = sorted(slow_pairs, key=lambda i: deadlines[i])
    v = len(slow_pairs) // 2
    tail_extra = []
    has_R = (len(ord_triples) > 0 and deadlines[ord_triples[-1]] >= h + 1)
    has_pos = (v >= 2 and deadlines[slow_pairs[-1]] >= 2 * h + 1)

    def strip_single(cal):
        if extra_single is None:
            return cal
        seen = False
        out = []
        for x in cal:
            if x == extra_single:
                if not seen:
                    out.append(x); seen = True
            else:
                out.append(x)
        return out

    if v == 0 and not extra_blocks:
        return list(ord_triples) * 3

    if has_R or has_pos:
        rem_ord, rem_slow = list(ord_triples), list(slow_pairs)
        if has_R:
            R_tid = rem_ord.pop()
            X_tid, Y_tid = rem_slow.pop(), rem_slow.pop(0)
            suf_case = 1
            gap_a = max(int(0.02 * h) + 5, 2 * (h - 1) - deadlines[X_tid] + 2, 2 * h - deadlines[Y_tid] + 2)
            tail_extra.append(Y_tid)
        else:
            Y1_tid, X1_tid, X2_tid, Y2_tid = rem_slow.pop(), rem_slow.pop(), rem_slow.pop(), rem_slow.pop(0)
            suf_case = 2
            gap_a = max(int(0.02 * h) + 5, 2 * (h - 1) - deadlines[X2_tid] + 4, 2 * h - deadlines[Y2_tid] + 4)
            tail_extra.extend([Y1_tid, Y2_tid])
        suf_len = gap_a + 10
        ret_tid = rem_ord.pop(0)
        V_rem = len(rem_slow) // 2
        virt_labels = []
        for i in range(V_rem):
            Y_t, X_t = rem_slow[i], rem_slow[V_rem + i]
            virt_labels.append((("VIRT", i), X_t, Y_t, min((deadlines[X_t] - 2 * h) // 2, 1) + 1))
            tail_extra.append(Y_t)
        min_BY = min((deadlines[Y_t] for _, _, Y_t, _ in virt_labels), default=2 * h)
        g_pre = max(int(0.02 * h) + 10, T - h - min_BY + 20)
        n_suf = suf_len - 2
        blk_need = sum(2 * q for _, _, q in extra_blocks)
        ge_h = [i for i in rem_ord if deadlines[i] >= h]
        pre_fill = ge_h[:g_pre]
        suf_fill = ge_h[g_pre:g_pre + n_suf]
        blk_fill = ge_h[g_pre + n_suf:g_pre + n_suf + blk_need]
        used = set(pre_fill) | set(suf_fill) | set(blk_fill)
        for _, Y_b, _ in extra_blocks:
            tail_extra.append(Y_b)
        mid_ord = [(i, min(deadlines[i] - h, 1) + 1) for i in rem_ord if i not in used]
        v_items = [(vid, allow) for vid, _, _, allow in virt_labels]
        v_map = {vid: (X_t, Y_t) for vid, X_t, Y_t, _ in virt_labels}
        mr1, mr2, mr3 = cumulative_insert(mid_ord + v_items)
        mr1 = expand_virt(mr1, v_map, 0)
        mr2 = expand_virt(mr2, v_map, 1)
        mr3 = expand_virt(mr3, v_map, 0)
        if extra_blocks:
            br1, br2, br3 = build_special_blocks([(i, 1) for i in blk_fill], extra_blocks)
            half = len(mr1) // 2
            mr1 = mr1[:half] + br1 + mr1[half:]
            mr2 = mr2[:half] + br2 + mr2[half:]
            mr3 = mr3[:half] + br3 + mr3[half:]
        a_rel = suf_len - 1 - gap_a
        if suf_case == 1:
            s1 = list(suf_fill) + [R_tid, X_tid]
            s2 = suf_fill[:a_rel] + [Y_tid] + suf_fill[a_rel:] + [R_tid]
            s3 = suf_fill[:a_rel] + [X_tid] + suf_fill[a_rel:] + [R_tid]
        else:
            s1 = list(suf_fill) + [X1_tid, X2_tid]
            s2 = suf_fill[:a_rel] + [Y2_tid] + suf_fill[a_rel:] + [Y1_tid]
            s3 = suf_fill[:a_rel] + [X1_tid, X2_tid] + suf_fill[a_rel:]
        cal = [ret_tid] * 3 + pre_fill + mr1 + s1 + pre_fill + mr2 + s2 + pre_fill + mr3 + s3 + tail_extra
        return strip_single(cal)

    if all(deadlines[i] <= 2 * h for i in slow_pairs):
        r1 = list(ord_triples) + slow_pairs[v:]
        r2 = list(ord_triples) + slow_pairs[:v]
        return strip_single(r1 + r2 + r1 + slow_pairs[:v])

    assert v == 1
    Y_tid, X_tid = slow_pairs[0], slow_pairs[1]
    exact_ord = [i for i in ord_triples if deadlines[i] == h]
    short_ord = [i for i in ord_triples if deadlines[i] < h]
    R0 = exact_ord.pop(0)
    p1, p2, p3 = [], [], []
    ex_idx = 0
    for A_tid in short_ord:
        bd = h - deadlines[A_tid]
        U_l = exact_ord[ex_idx:ex_idx + bd - 1]; ex_idx += bd - 1
        V_l = exact_ord[ex_idx:ex_idx + bd - 1]; ex_idx += bd - 1
        p1.extend(U_l + V_l + [A_tid])
        p2.extend(U_l + [A_tid] + V_l)
        p3.extend([A_tid] + U_l + V_l)
    rest_ex = exact_ord[ex_idx:]
    r1_a, r2_a, r3_a = p1 + rest_ex, p2 + rest_ex, p3 + rest_ex
    mid_c, lp = h // 2, len(p1)
    cal = ([R0, R0] + r1_a
           + [R0] + r2_a[:mid_c] + [Y_tid] + r2_a[mid_c:]
           + r3_a[:lp] + [X_tid] + r3_a[lp:]
           + [Y_tid, X_tid])
    return strip_single(cal)


def solve_k0_r0(
    deadlines, W, T, e, F_cnt, ord_triples, long_triples, N_list,
    guards, paths, F_path, virt_pairs, singles, h, events
):
    G = len(guards)
    q = len(N_list) + G
    c = len(singles)
    if q == 0 and c == 0:
        return solve_section9(deadlines, W, T, ord_triples, virt_pairs, [], h, events=events)

    V = len(virt_pairs) // 2
    virt_labels = []
    tail_extra = list(long_triples)
    for i in range(V):
        Y_t, X_t = virt_pairs[i], virt_pairs[V + i]
        virt_labels.append((("VIRT", i), X_t, Y_t, min((deadlines[X_t] - 2 * h) // 2, 1)))
        tail_extra.append(Y_t)
    virt_items = [(vid, allow) for vid, _, _, allow in virt_labels]
    virt_map = {vid: (X_t, Y_t) for vid, X_t, Y_t, _ in virt_labels}

    ord_items = [(tid, min(deadlines[tid] - h, 1)) for tid in ord_triples]
    total_sum = sum(b for _, b in ord_items) + sum(b for _, b in virt_items)
    e_lam_00 = 8.0 * 4.0 * float(LAM) / (9.0 + 6.0 * float(LAM))
    err_base = 25.0 * F_cnt / h
    sigma = 2.5 * float(THETA) + 0.005 + 25.0 * F_cnt / h
    tau = e_lam_00 + err_base + 3.1 * float(THETA) + 0.012 + 35.0 * F_cnt / h

    Q_ord = max(h - W, 0)
    min_BY = min((deadlines[Y_t] for _, _, Y_t, _ in virt_labels), default=2 * W)
    I_r2 = list(N_list) + [guards[j][0] for j in range(G)]
    I_r3 = list(N_list) + [("KEY", j) for j in range(G)]
    I_cnt = len(I_r2)
    s_ret = max(I_cnt - c, 0) // 3
    L_cnt = max(c - I_cnt, 0) // 3
    open1_len = I_cnt + L_cnt
    g_left = max(0, T - open1_len - h - min_BY + 1) if virt_labels else 0
    g_right = max(Q_ord, (2 * h - min_BY + 1) if virt_labels else 0)
    U0 = max((-allow for _, allow in virt_items if allow < 0), default=0)

    if total_sum >= sigma * h:
        events["k0 r0 no-bonus"] += 1
        rem_ord = list(ord_triples)
        open1 = [t for t in rem_ord[:s_ret] for _ in range(3)] + singles[:c - 2 * L_cnt]
        rem_ord = rem_ord[s_ret:]
        open2 = singles[c - 2 * L_cnt:c - L_cnt] + I_r2
        open3 = singles[c - L_cnt:] + I_r3
        o_items = [(tid, min(deadlines[tid] - h, 1)) for tid in rem_ord]
        if virt_labels:
            r1, r2, r3 = cumulative_insert_virtual_guarded(o_items, virt_items, g_left, g_right)
        else:
            pos_o = sorted([(b, lid) for lid, b in o_items if b >= 0])
            stat_r = [lid for _, lid in pos_o[:Q_ord]]
            sset = set(stat_r)
            r1, r2, r3 = cumulative_insert([it for it in o_items if it[0] not in sset])
            r1, r2, r3 = r1 + stat_r, r2 + stat_r, r3 + stat_r
        r1, r2, r3 = expand_virt(r1, virt_map, 0), expand_virt(r2, virt_map, 1), expand_virt(r3, virt_map, 0)
        act1, act2, act3 = place_paths(T, h, len(open1), r1, r2, r3, guards, paths, p_shift=1)
        return finalize_paths(open1, act1, [], open2, act2, [], open3, act3, [], guards, paths, tail_extra)

    D = G / 6.0 - 0.5 * F_path
    D_eff, tau_eff = D, tau
    if q == 1 and c == 1 and G == 1:
        C1 = singles[0]
        v_s = deadlines[C1] / h - 2.0
        tau_eff = err_base + 3.1 * float(THETA) + 0.012 + 35.0 * F_cnt / h
        D_eff = D - max(0.0, h / deadlines[C1] - 1.0 / 3.0)
        if v_s < 0.06 and F_path < 0.08:
            events["q1 c1 G1 sec9"] += 1
            extra_blocks = [(st_a[0], st_A[0], max((2 * h - st_a[1] + 1) // 2, 3)) for st_A, st_a in paths[0]]
            return solve_section9(
                deadlines, W, T, ord_triples, list(virt_pairs) + [guards[0][0], C1],
                extra_blocks, h, extra_single=C1, events=events
            )

    events[f"k0 r0 bonus G{min(G, 4)}"] += 1
    J = max(1, math.ceil((D_eff + tau_eff) * h))
    rem_ord = list(ord_triples)
    moved_key_guards = set()
    if (q == 1 and c == 1) or (q == 0 and c == 3):
        R_qc = rem_ord.pop()
        open1, open2_base, open3_base = [R_qc, R_qc], [R_qc], []
        if q == 1 and c == 1:
            if G == 1:
                move_r2, move_r3, moved_key_guards = [guards[0][0]], [("KEY", 0), singles[0]], {0}
            else:
                move_r2, move_r3 = [N_list[0]], [N_list[0], singles[0]]
        else:
            move_r2, move_r3 = [singles[0]], [singles[1], singles[2]]
    else:
        open1 = [t for t in rem_ord[:s_ret] for _ in range(3)] + singles[:c - 2 * L_cnt]
        rem_ord = rem_ord[s_ret:]
        r2_s, r3_s = list(singles[c - 2 * L_cnt:c - L_cnt]), list(singles[c - L_cnt:])
        r2_N, r3_N = list(N_list), list(N_list)
        r2_G, r3_G = [guards[j][0] for j in range(G)], [("KEY", j) for j in range(G)]
        if G >= 2:
            S_vals = sorted([(1.0 - guards[j][2] - sum(st[1][2] for st in paths[j]), j) for j in range(G)], reverse=True)
            ga, gb = S_vals[0][1], S_vals[1][1]
            r2_G.remove(guards[ga][0]); r3_G.remove(("KEY", ga)); r3_G.remove(("KEY", gb))
            move_r2, move_r3, moved_key_guards = [guards[ga][0]], [("KEY", ga), ("KEY", gb)], {ga, gb}
        elif G == 1:
            r2_G.remove(guards[0][0]); r3_G.remove(("KEY", 0))
            move_r2, move_r3, moved_key_guards = [guards[0][0]], [("KEY", 0)], {0}
            best_N = r3_N[-1] if r3_N else None
            best_S = r3_s[-1] if r3_s else None
            if best_S is not None and (best_N is None or deadlines[best_S] - 2 * h >= deadlines[best_N] - h):
                r3_s.remove(best_S); move_r3.append(best_S)
            elif len(r3_N) == 1 and c == 2 and deadlines[best_N] < h + J + 20:
                R_sw = rem_ord.pop()
                C_mv = singles[-1]
                open1.remove(C_mv)
                open1 = [R_sw, R_sw] + open1
                r2_s = [R_sw] + r2_s
                move_r3.append(C_mv)
                events["G1 N1 c2 swap"] += 1
            else:
                r3_N.remove(best_N); move_r3.append(best_N)
        else:
            if len(r2_N) >= 2:
                n1, n2 = r2_N[-1], r2_N[-2]
                r2_N.remove(n1); r3_N.remove(n1); r3_N.remove(n2)
                move_r2, move_r3 = [n1], [n1, n2]
            elif len(r2_N) == 1:
                n1 = r2_N.pop(); r3_N.remove(n1); s1 = r3_s.pop()
                move_r2, move_r3 = [n1], [n1, s1]
            else:
                s1, s2, s3 = r2_s.pop(), r3_s.pop(), r3_s.pop()
                move_r2, move_r3 = [s1], [s2, s3]
        open2_base = r2_s + r2_N + r2_G
        open3_base = r3_s + r3_N + r3_G

    o_items = [(tid, min(deadlines[tid] - h, 1)) for tid in rem_ord]
    if virt_labels and J >= g_left + U0 + len(virt_items) + 20:
        events["V in prefix"] += 1
        pos_o = sorted([(b, lid) for lid, b in o_items if b >= 0])
        stat_r = [lid for _, lid in pos_o[:Q_ord]]
        sset = set(stat_r)
        free_o = [it for it in o_items if it[0] not in sset]
        M_suf_free = (len(o_items) + len(virt_items) - J) - Q_ord
        suf_ord, pre_raw = select_subset_with_target(free_o, M_suf_free, 2 * max(Q_ord, 1) + Q_ord + 12, stop_if_all_ge=0)
        pr1, pr2, pr3 = cumulative_insert_virtual_guarded(
            [(t, b + 1) for t, b in pre_raw], [(v, a + 1) for v, a in virt_items], g_left, 0
        )
        pr1, pr2, pr3 = expand_virt(pr1, virt_map, 0), expand_virt(pr2, virt_map, 1), expand_virt(pr3, virt_map, 0)
        sr1, sr2, sr3 = cumulative_insert(suf_ord)
        sr1, sr2, sr3 = sr1 + stat_r, sr2 + stat_r, sr3 + stat_r
    else:
        if virt_labels:
            events["V in suffix"] += 1
        pre_raw, suf_ord = select_subset_with_target(o_items, J, 4 * max(Q_ord, 1) + Q_ord + 12 - J, stop_if_all_ge=-1)
        pr1, pr2, pr3 = cumulative_insert([(t, b + 1) for t, b in pre_raw])
        if virt_labels:
            sr1, sr2, sr3 = cumulative_insert_virtual_guarded(suf_ord, virt_items, max(0, g_left - J), g_right)
            sr1, sr2, sr3 = expand_virt(sr1, virt_map, 0), expand_virt(sr2, virt_map, 1), expand_virt(sr3, virt_map, 0)
        else:
            pos_s = sorted([(b, lid) for lid, b in suf_ord if b >= 0])
            stat_r = [lid for _, lid in pos_s[:Q_ord]]
            sset = set(stat_r)
            sr1, sr2, sr3 = cumulative_insert([it for it in suf_ord if it[0] not in sset])
            sr1, sr2, sr3 = sr1 + stat_r, sr2 + stat_r, sr3 + stat_r

    act1, act2, act3 = place_paths(
        T, h, len(open1), pr1 + sr1, pr2 + sr2, pr3 + sr3, guards, paths, p_shift=2,
        bonus_cut=(J, move_r2, move_r3), moved_key_guards=moved_key_guards
    )
    return finalize_paths(open1, act1, [], open2_base, act2, [], open3_base, act3, [], guards, paths, tail_extra)


def solve_r2_G2_conv(
    deadlines, W, T, e, F_cnt, ord_triples, long_triples,
    N_list, middle_pairs, virt_pairs, singles, h_old, events
):
    h = h_old - 1
    middle_pairs = sorted(middle_pairs, key=lambda i: deadlines[i])
    v = len(middle_pairs) // 2
    spec_pairs = [(middle_pairs[v + t], middle_pairs[t]) for t in range(v)]
    tail_extra = list(long_triples) + [Y_t for _, Y_t in spec_pairs]

    k, test_type = find_best_k(deadlines, ord_triples, N_list, singles, virt_pairs, h, 0)
    if k >= 1:
        events[f"conv test {test_type}"] += 1
        return solve_conv_pos_k(deadlines, W, T, ord_triples, N_list, spec_pairs, virt_pairs, singles, h, k, test_type, tail_extra)
    if len(ord_triples) >= 3 and all(deadlines[ord_triples[-3 + idx]] >= h + idx for idx in range(3)):
        events["conv weaker"] += 1
        return solve_conv_pos_k(deadlines, W, T, ord_triples, N_list, spec_pairs, virt_pairs, singles, h, 1, 1, tail_extra, weaker=True)
    if len(ord_triples) > 0 and deadlines[ord_triples[-1]] >= h + 1:
        events["conv branch A"] += 1
        return solve_conv_branchA(deadlines, W, T, ord_triples, N_list, spec_pairs, virt_pairs, singles, h, tail_extra)
    events["conv branch B"] += 1
    return solve_conv_branchB(deadlines, W, T, ord_triples, N_list, spec_pairs, virt_pairs, singles, h, tail_extra)


def solve_conv_pos_k(
    deadlines, W, T, ord_triples, N_list, spec_pairs, virt_pairs, singles, h, k, test_type, tail_extra, weaker=False
):
    w, z = h - k, 3 * k
    rem_ord, rem_N, rem_s, rem_vp = list(ord_triples), list(N_list), list(singles), list(virt_pairs)
    term1, term2, term3 = [], [], []
    tail_extra = list(tail_extra)
    ell_lists = None
    if test_type == 1:
        sel = rem_ord[-z:]; del rem_ord[-z:]
        term1, term2, term3 = list(sel), list(sel), list(sel)
    elif test_type == 2:
        sel = rem_N[-3 * z:]; del rem_N[-3 * z:]
        ell1, ell2, ell3 = [], [], []
        for i in range(z):
            x1, x2, x3 = sel[3 * i], sel[3 * i + 1], sel[3 * i + 2]
            ell1.append(x1); term2.append(x1); term1.append(x2); ell3.append(x2); ell2.append(x3); term3.append(x3)
        ell_lists = (ell1, ell2, ell3)
    elif test_type == 3:
        sel = rem_s[-3 * z:]; del rem_s[-3 * z:]
        term1, term2, term3 = sel[:z], sel[z:2 * z], sel[2 * z:3 * z]
    elif test_type == 4:
        sel = rem_vp[-2 * z:]; del rem_vp[-2 * z:]
        for i in range(z):
            Y_t, X_t = sel[i], sel[z + i]
            term1.append(X_t); term2.append(Y_t); term3.append(X_t); tail_extra.append(Y_t)

    cap_clip = 1 if weaker else (2 * k + 1)
    p_shift = 2 if weaker else (3 * k + 1)
    V_rem = len(rem_vp) // 2
    virt_labels = []
    for i in range(V_rem):
        Y_t, X_t = rem_vp[i], rem_vp[V_rem + i]
        virt_labels.append((("VIRT", i), X_t, Y_t, min((deadlines[X_t] - 2 * h) // 2, cap_clip) + k))
        tail_extra.append(Y_t)

    I_cnt, c_p = len(rem_N), len(rem_s)
    s_ret, L_cnt = max(I_cnt + z - c_p, 0) // 3, max(c_p - I_cnt - z, 0) // 3
    open1 = [t for t in rem_ord[:s_ret] for _ in range(3)] + rem_s[:c_p - 2 * L_cnt]
    rem_ord = rem_ord[s_ret:]
    open2 = rem_s[c_p - 2 * L_cnt:c_p - L_cnt] + rem_N
    open3 = rem_s[c_p - L_cnt:] + rem_N

    blocks1 = [(spec_pairs[0][0], spec_pairs[0][1], max((max(0, 2 * w - deadlines[spec_pairs[0][0]]) + 1) // 2, p_shift + 1))]
    blocks2 = [(X_t, Y_t, max((max(0, 2 * w - deadlines[X_t]) + 1) // 2, p_shift + 1)) for X_t, Y_t in spec_pairs[1:]]
    W1_o, W2_o = sum(2 * q for _, _, q in blocks1), sum(2 * q for _, _, q in blocks2)
    W1_t, W2_t = W1_o + len(blocks1), W2_o + len(blocks2)
    open1_len = len(open1)
    ell_z = z if ell_lists is not None else 0
    M_act = w - I_cnt - L_cnt - z
    mid_idx = h // 2 - open1_len
    Left_len = mid_idx - W1_t
    Right_len = M_act - mid_idx - ell_z - W2_t

    Q_ord = max(w - W, 0)
    ord_items = [(tid, min(deadlines[tid] - h, cap_clip) + k) for tid in rem_ord]
    virt_items = [(vid, allow) for vid, _, _, allow in virt_labels]
    virt_map = {vid: (X_t, Y_t) for vid, X_t, Y_t, _ in virt_labels}
    pos_o = sorted([(b, lid) for lid, b in ord_items if b >= 0])
    stat_r = [lid for _, lid in pos_o[:Q_ord]]
    sset = set(stat_r)
    free_o = [it for it in ord_items if it[0] not in sset]

    t_ord = 2 * (Q_ord + 1) * p_shift + Q_ord + p_shift + 10
    b1_o, free_o = select_subset_with_target(free_o, W1_o, W1_o + t_ord, stop_if_all_ge=1)
    b2_o, free_o = select_subset_with_target(free_o, W2_o, W2_o + t_ord, stop_if_all_ge=1)
    r_o, l_o = select_subset_with_target(free_o, Right_len - Q_ord, t_ord, stop_if_all_ge=0)
    min_BY = min((deadlines[Y_t] for _, _, Y_t, _ in virt_labels), default=2 * W)
    g_left = max(0, T - open1_len - w - min_BY + 1) if virt_labels else 0

    lr1, lr2, lr3 = cumulative_insert_virtual_guarded(l_o, virt_items, g_left, 0)
    lr1, lr2, lr3 = expand_virt(lr1, virt_map, 0), expand_virt(lr2, virt_map, 1), expand_virt(lr3, virt_map, 0)
    b1r1, b1r2, b1r3 = build_special_blocks(b1_o, blocks1)
    b2r1, b2r2, b2r3 = build_special_blocks(b2_o, blocks2)
    rr1, rr2, rr3 = cumulative_insert(r_o)
    e1, e2, e3 = ell_lists if ell_lists is not None else ([], [], [])
    return (open1 + lr1 + b1r1 + e1 + b2r1 + rr1 + stat_r + term1
            + open2 + lr2 + b1r2 + e2 + b2r2 + rr2 + stat_r + term2
            + open3 + lr3 + b1r3 + e3 + b2r3 + rr3 + stat_r + term3 + tail_extra)


def solve_conv_branchA(deadlines, W, T, ord_triples, N_list, spec_pairs, virt_pairs, singles, h, tail_extra):
    rem_ord = list(ord_triples)
    R_tid = rem_ord.pop()
    X1, Y1 = spec_pairs[0]
    I_cnt, c_cnt = len(N_list), len(singles)
    s_ret, L_cnt = max(I_cnt - c_cnt, 0) // 3, max(c_cnt - I_cnt, 0) // 3
    ret0 = rem_ord.pop(0)
    open1 = [ret0] * 3 + [t for t in rem_ord[:s_ret] for _ in range(3)] + singles[:c_cnt - 2 * L_cnt]
    rem_ord = rem_ord[s_ret:]
    open2 = singles[c_cnt - 2 * L_cnt:c_cnt - L_cnt] + list(N_list)
    open3 = singles[c_cnt - L_cnt:] + list(N_list)

    V = len(virt_pairs) // 2
    virt_labels, tail_extra = [], list(tail_extra)
    for i in range(V):
        Y_t, X_t = virt_pairs[i], virt_pairs[V + i]
        virt_labels.append((("VIRT", i), X_t, Y_t, min((deadlines[X_t] - 2 * h) // 2, 1)))
        tail_extra.append(Y_t)
    v_items = [(vid, a + 1) for vid, _, _, a in virt_labels]
    v_map = {vid: (X_t, Y_t) for vid, X_t, Y_t, _ in virt_labels}

    M_act = h - 3 - I_cnt - L_cnt
    Left_len = h // 2 - I_cnt - L_cnt - 2
    Right_len = M_act - Left_len
    blocks = [(X_t, Y_t, max((max(0, 2 * (h - 1) - deadlines[X_t]) + 1) // 2, 3)) for X_t, Y_t in spec_pairs[1:]]
    W_bo = sum(2 * q for _, _, q in blocks)
    Q_ord = max(h - W, 0)
    ord_items = [(tid, min(deadlines[tid] - h, 1)) for tid in rem_ord]
    pos_o = sorted([(b, lid) for lid, b in ord_items if b >= 0])
    stat_r = [lid for _, lid in pos_o[:Q_ord]]
    sset = set(stat_r)
    free_o = [it for it in ord_items if it[0] not in sset]
    t_ord = 2 * max(Q_ord, 1) * 2 + Q_ord + 12
    r_o, free_o = select_subset_with_target(free_o, Right_len - Q_ord, t_ord, stop_if_all_ge=0)
    b_o, l_raw = select_subset_with_target(free_o, W_bo, t_ord, stop_if_all_ge=0)
    min_BY = min((deadlines[Y_t] for _, _, Y_t, _ in virt_labels), default=2 * W)
    g_left = max(0, T - (h + 2 + I_cnt + L_cnt) - min_BY + 1) if virt_labels else 0

    lr1, lr2, lr3 = cumulative_insert_virtual_guarded([(t, b + 1) for t, b in l_raw], v_items, g_left, 0)
    lr1, lr2, lr3 = expand_virt(lr1, v_map, 0), expand_virt(lr2, v_map, 1), expand_virt(lr3, v_map, 0)
    br1, br2, br3 = build_special_blocks([(t, b + 1) for t, b in b_o], blocks)
    rr1, rr2, rr3 = cumulative_insert(r_o)
    return (open1 + lr1 + br1 + rr1 + stat_r + [R_tid, X1]
            + open2 + lr2 + br2 + [Y1] + rr2 + stat_r + [R_tid]
            + open3 + lr3 + br3 + [X1] + rr3 + stat_r + [R_tid] + tail_extra)


def solve_conv_branchB(deadlines, W, T, ord_triples, N_list, spec_pairs, virt_pairs, singles, h, tail_extra):
    q, c = len(N_list), len(singles)
    rem_ord = list(ord_triples)
    if (q == 1 and c == 1) or (q == 0 and c == 3):
        R_qc = rem_ord.pop()
        open1, open2, open3 = [R_qc, R_qc], [R_qc], []
        move_r2, move_r3 = ([N_list[0]], [N_list[0], singles[0]]) if q == 1 else ([singles[0]], [singles[1], singles[2]])
    else:
        s_ret, L_cnt = max(q - c, 0) // 3, max(c - q, 0) // 3
        open1 = [t for t in rem_ord[:s_ret] for _ in range(3)] + singles[:c - 2 * L_cnt]
        rem_ord = rem_ord[s_ret:]
        r2_s, r3_s = list(singles[c - 2 * L_cnt:c - L_cnt]), list(singles[c - L_cnt:])
        r2_N, r3_N = list(N_list), list(N_list)
        if len(r2_N) >= 2:
            n1, n2 = r2_N[-1], r2_N[-2]
            r2_N.remove(n1); r3_N.remove(n1); r3_N.remove(n2)
            move_r2, move_r3 = [n1], [n1, n2]
        elif len(r2_N) == 1:
            n1 = r2_N.pop(); r3_N.remove(n1); s1 = r3_s.pop()
            move_r2, move_r3 = [n1], [n1, s1]
        else:
            s1, s2, s3 = r2_s.pop(), r3_s.pop(), r3_s.pop()
            move_r2, move_r3 = [s1], [s2, s3]
        open2, open3 = r2_s + r2_N, r3_s + r3_N

    V = len(virt_pairs) // 2
    virt_labels, tail_extra = [], list(tail_extra)
    for i in range(V):
        Y_t, X_t = virt_pairs[i], virt_pairs[V + i]
        virt_labels.append((("VIRT", i), X_t, Y_t, min((deadlines[X_t] - 2 * h) // 2, 1)))
        tail_extra.append(Y_t)
    v_items = [(vid, a + 1) for vid, _, _, a in virt_labels]
    v_map = {vid: (X_t, Y_t) for vid, X_t, Y_t, _ in virt_labels}

    J = int(0.35 * h)
    blocks = [(X_t, Y_t, max((max(0, 2 * (h - 1) - deadlines[X_t]) + 1) // 2, 3)) for X_t, Y_t in spec_pairs]
    W_bo = sum(2 * q for _, _, q in blocks)
    Q_ord = max(h - W, 0)
    ord_items = [(tid, min(deadlines[tid] - h, 1)) for tid in rem_ord]
    pos_o = sorted([(b, lid) for lid, b in ord_items if b >= 0])
    stat_r = [lid for _, lid in pos_o[:Q_ord]]
    sset = set(stat_r)
    free_o = [it for it in ord_items if it[0] not in sset]
    short_o = [it for it in free_o if it[1] < 0]
    exact_o = [it for it in free_o if it[1] == 0]
    Suf_len = len(ord_items) + len(v_items) + len(blocks) - J
    blk_o = exact_o[:W_bo]
    suf_o = exact_o[W_bo:W_bo + Suf_len - Q_ord]
    left_o = [(t, b + 1) for t, b in (short_o + exact_o[W_bo + Suf_len - Q_ord:])]
    min_BY = min((deadlines[Y_t] for _, _, Y_t, _ in virt_labels), default=2 * W)
    g_left = max(0, T - (len(open1) + h - 1) - min_BY + 1) if virt_labels else 0

    lr1, lr2, lr3 = cumulative_insert_virtual_guarded(left_o, v_items, g_left, 0)
    lr1, lr2, lr3 = expand_virt(lr1, v_map, 0), expand_virt(lr2, v_map, 1), expand_virt(lr3, v_map, 0)
    br1, br2, br3 = build_special_blocks([(t, 1) for t, _ in blk_o], blocks)
    sr = [t for t, _ in suf_o] + stat_r
    return (open1 + lr1 + br1 + sr
            + open2 + lr2 + br2 + move_r2 + sr
            + open3 + lr3 + br3 + move_r3 + sr + tail_extra)


# ----------------------------------------------------------------------
# Targeted + seeded verification harness
# ----------------------------------------------------------------------

def make_instance(W, triples_spec, pairs_list, singles_list, target_a=None):
    explicit = [d for d, cnt in triples_spec for _ in range(cnt)]
    if target_a is None:
        target_a = W
    rem_t = target_a - len(explicit)
    used = F()
    for d, cnt in Counter(explicit + list(pairs_list) + list(singles_list)).items():
        used += F(cnt, d)
    rem_d = F(1) - used
    assert rem_d > 0
    if rem_t > 0:
        d0 = max(W, math.floor(F(rem_t) / rem_d))
        need = math.ceil((F(rem_t, d0) - rem_d) * d0 * (d0 + 1))
        if need < 0:
            need = 0
        if need > rem_t:
            d0 += 1
            need = max(0, math.ceil((F(rem_t, d0) - rem_d) * d0 * (d0 + 1)))
        bulk = [d0] * (rem_t - need) + [d0 + 1] * need
    else:
        bulk = []
    dl = sorted(explicit + bulk + list(pairs_list) + list(singles_list))
    check_density(dl)
    return dl


def targeted():
    events = Counter()
    restored = 0

    def exercise(dl, expect_key, do_restore=False):
        nonlocal restored
        check_density(dl)
        before = events[expect_key]
        cal, T, demands = construct_calendar(dl, events)
        audit_mixed(cal, demands, dl)
        assert events[expect_key] == before + 1, f"expected {expect_key}, got {dict(events)}"
        if do_restore:
            restore_and_audit(dl, cal, demands)
            restored += 1

    # 1. All 4 tests at k >= 1 (including instances violating wide_rows.md R <= 1/4)
    W = 360000
    exercise(make_instance(W, [(W, 1), (W + 10, 12)],
                           [int(1.65*W), int(1.75*W), int(1.85*W), int(1.90*W), int(1.995*W), int(1.998*W)], []),
             "test 1", do_restore=True)
    W = 330000
    exercise(make_instance(W, [(W, 1)],
                           [int(1.509*W)]*10 + [int(1.60*W), int(1.70*W), int(1.85*W), int(1.995*W), int(1.998*W)],
                           [], target_a=W - 8),
             "test 2")
    W = 550000
    exercise(make_instance(W, [(W, 1)],
                           [int(1.65*W), int(1.75*W), int(1.85*W), int(1.90*W),
                            int(1.995*W), int(1.996*W), int(1.997*W), int(1.998*W)],
                           [3*W + 14]*11, target_a=W - 4),
             "test 3")
    W = 460000
    exercise(make_instance(W, [(W, 1)],
                           [int(1.995*W)]*10 + [2*W + 5]*8 + [int(1.7*W)],
                           [int(2.9*W)], target_a=W - 10),
             "test 4")

    # 2. Weaker ordinary endpoints (r = 1 and r = 2)
    W = 360000
    exercise(make_instance(W, [(W, 1)], [int(1.7*W)]*6, []), "weaker r=2")
    W = 190000
    exercise(make_instance(W, [(W, 1), (int(1.05*W), 1), (W + 1, 500)], [], [int(2.9*W)]*6), "weaker r=1")

    # 3. k = 0, r = 0: no-bonus, bonus G=0, G=1 (with |N|=1, c=2 swap!), G=2, G=3, (q,c)=(0,3), q=c=G=1 sec9, q=c=0 sec9
    W = 300000
    exercise(make_instance(W, [(W, 1)], [int(1.53*W)]*5, []), "k0 r0 no-bonus")
    W = 190000
    exercise(make_instance(W, [(W, 1), (W + 1, 2000)], [int(1.509*W)]*3, []), "k0 r0 bonus G0", do_restore=True)
    # G=1, |N|=1, c=2, d(N0) = 1.15h -> forces G1 N1 c2 swap!
    # Need sum(ord) < sigma*h (here h = W + 2, so put bulk at W + 2 with enough W + 1 so sum < 0):
    W = 250000
    h_sw = W + 2
    # Cost of 1 long triple at 1.15W + 1 middle pair at 1.95W + 2 virt at 1.995W + 2 singles at 2.95W:
    # 1/1.15 + 1/1.95 + 2/1.995 + 2/2.95 = 0.8696 + 0.5128 + 1.0025 + 0.6780 = 3.0629.
    # For W triples to save >= 3.0629 relative to W: at W+2, each saves 2/W -> W-2 triples at W+2 save ~2 (not enough!).
    # So use p = 1 (a = W - 1): then triples only need to save ~2.0629!
    # Check counts for a = W - 1 (p=1), e = 5 => 2b + c = 8 => b = 3 (1 middle + 2 virt), c = 2, d = 1!
    # 3h - r = 3W + 5 - d(1) - V(1) = 3W + 3 => h = W + 1, r = 0!
    # At W + 1: 1/1.15 + 1/1.95 + 2/1.995 + 2/2.95 = 3.0629 > 2. Wait: for p=1, a=W-1 triples at W+1 save 1 from p=1 + 1 from W+1 = 2 < 3.0629!
    # Use p = 2 (a = W - 2), e = 5 => 2b+c = 11 => b = 5 (1 middle + 4 virt), c = 1 (not c=2).
    # Use p = 2, e = 6 => 2b+c = 12 => b = 5 (1 middle + 4 virt -> V=2), c = 2, d = 1!
    # 3h - r = 3W + 6 - 1 - 2 = 3W + 3 => h = W + 1, r = 0!
    # Density of suffix: 1/1.15 + 1/1.95 + 4/1.995 + 2/2.95 = 4.065; a = W - 2 triples at W + 1 save 2 + 1 = 3 < 4.065.
    # Wait: why did suffix cost 1 more than 3? Because d=1 is a TRIPLE (included in a!), NOT extra!!
    # So a - d = W - 1 ordinary triples save ~1 + 1 = 2, plus d=1 long triple at 1.15W saves 0.1304, total 2.1304,
    # while b=3 pairs + c=2 singles cost 0.5128 + 1.0025 + 0.6780 = 2.1933!
    # Take W + 1 for ordinary? With a = W, p = 0, e = 8 => h = W + 2:
    # Ordinary triples at W + 2 save 2, long triple at 1.15W saves 0.1304, total 2.1304 < 2.1933,
    # so only 0.063*W triples need W + 3 (sum ~ +0.063W), wait: we want sum < sigma*h = 0.026*h!
    # Make pairs slightly larger (2W+1) and singles 3W+5 so suffix cost = 1/1.98 + 2/2 + 2/3 = 2.172,
    # and d(N0) = 1.18W (still < 1.24h, saves 0.153)! 2 + 0.153 = 2.153 vs 2.172 => only 0.019*W at W+3 < sigma*h!!
    W = 250000
    exercise(make_instance(W, [(W, 1), (int(1.18*W), 1)],
                           [int(1.98*W), 2*W, 2*W + 1], [3*W + 4, 3*W + 5]),
             "G1 N1 c2 swap", do_restore=True)

    W = 430000
    exercise(make_instance(W, [(W, 1), (W + 3, 20000)],
                           [int(1.80*W), int(1.82*W), int(1.85*W), int(1.88*W), int(1.90*W), int(1.92*W)],
                           [int(2.95*W)]*2),
             "k0 r0 bonus G2")
    W = 400000
    exercise(make_instance(W, [(W, 1), (W + 3, 40000)],
                           [int(1.52*W), int(1.52*W), int(1.94*W), int(1.94*W), int(1.94*W)],
                           [int(2.95*W)]*3),
             "k0 r0 bonus G3")
    W = 220000
    exercise(make_instance(W, [(W, 1)], [int(1.995*W), 2*W + 2], [3*W + 5]*3),
             "V in prefix")
    W = 220000
    exercise(make_instance(W, [(W, 1)], [int(1.97*W), int(1.995*W), int(1.996*W)], [2*(W + 2) + 5]),
             "q1 c1 G1 sec9", do_restore=True)
    W = 190000
    exercise(make_instance(W, [(W, 1), (W + 1, 20)], [2*(W + 2) - 2], [2*(W + 2) + 200], target_a=W + 1),
             "section 9", do_restore=True)
    W = 370000
    exercise(make_instance(W, [(W, 1), (W + 2, 100)], [int(1.998*W)]*4 + [2*(W + 3), 2*(W + 3) + 1], []),
             "section 9")

    # 4. Section 6: r = 1 breakup of step, breakup of virtual, chain (singles & d_Z < 1.15h)
    W = 280000
    exercise(make_instance(W, [(W, 1), (W + 2, 50000)],
                           [int(1.65*W), int(1.70*W), int(1.80*W), int(1.85*W)], [int(2.9*W)]),
             "breakup step")
    W = 190000
    exercise(make_instance(W, [(W, 1), (W + 1, 50000)], [int(1.995*W), int(1.996*W)], [int(2.9*W)]*2),
             "breakup virtual")
    W = 160000
    exercise(make_instance(W, [(W, 1), (W + 1, 10000)], [], [int(2.8*W)]*5),
             "r1 chain singles", do_restore=True)
    # r1 chain with d_Z < 1.15h and ALL ordinary <= h = W + 2:
    # d = 1 at 1.10W (saves 0.0909), c = 6 singles at 3W + 5 (cost 2.000):
    # W - 1 ordinary triples at W + 2 save 2.000, total 2.0909 > 2.000 -> ALL ordinary <= W + 2 = h!
    W = 190000
    exercise(make_instance(W, [(W, 1), (int(1.10*W), 1)], [], [3*W + 5]*6),
             "r1 chain late singles", do_restore=True)

    # 5. Section 7: (r, G) = (2, 2), F < 3/10 conversion (k'>=1 test 1, test 2, branch A, branch B!)
    W = 250000
    exercise(make_instance(W, [(W, 1), (W + 15, 20)],
                           [int(1.88*W), int(1.92*W), int(1.94*W), int(1.96*W)], []),
             "conv test 1")
    W = 380000
    exercise(make_instance(W, [(W, 1)],
                           [int(1.508*W)]*10 + [int(1.90*W), int(1.93*W), int(1.95*W), int(1.97*W)],
                           [int(2.9*W)], target_a=W - 7),
             "conv test 2")
    W = 210000
    exercise(make_instance(W, [(W, 1)], [int(1.95*W)]*2, [int(2.95*W)]*3),
             "conv branch A", do_restore=True)
    # conv branch B: ALL ordinary <= h' = W + 2!
    # e = 7, b = 2 at 1.98W (cost 1.0101), c = 3 at 3W + 6 (cost 1.0000), total pair+single = 2.0101!
    # Wait: W triples at W + 2 save 2.000 < 2.0101 (so need 0.01W at W + 3 -> Branch A!).
    # To get ALL ordinary <= h' = W + 2, use 1 short N-pair? No, use e = 7, p = 0 with 2 middle pairs at 1.985W
    # + 2 virtual pairs? No: e = 10, b = 3? No, need G = 2 (even middle pairs) and r = 2!
    # Try e = 7, a = W (h_old = W+3, r=2, h' = W+2): need pair+single cost <= 2!
    # Can 2 middle pairs (B <= 1.9915W -> cost >= 2/1.9915 = 1.0043) + 3 singles (C < 3W+7 -> cost > 0.9999) be <= 2?!
    # No, 1.0043 + 0.9999 = 2.0042 > 2! Wait: add 1 long triple d=1? Then T - d = 3W + 6 -> r = 0!
    # Add d = 1 AND e = 8 (3h - r = 3W + 7 => h_old = W + 3, r = 2, h' = W + 2):
    # b = 2 at 1.985W (1.0076) + c = 4? No, 2b+c = 8 => c = 4 (cost 1.3333) -> total 2.34 > 2!
    # Add a SHORT N-pair! e = 9, b = 3 (1 short N-pair at 1.509W + 2 middle at 1.985W), c = 3 -> 2b+c = 9 -> r = 0!
    # Need r = 2 with N-pairs! 2b_N + 2b_m + c = 3p + e, and e - d - V - P = 3u + 1 (so r = 2, h_old = W+u+1, h' = W+u)!
    # Take p = 0, e = 10, b = 5 (3 short N-pairs at 1.509W + 2 middle at 1.985W), c = 0!
    # 3h - r = 3W + 10 => h_old = W + 4, r = 2, h' = W + 3!
    # Suffix cost: 3/1.509 + 2/1.985 = 1.9881 + 1.0076 = 2.9957 < 3.0000!!
    # So W triples at W + 3 = h' save 3.0000 > 2.9957 -> ALL ordinary <= h' -> Branch B!!
    W = 310000
    exercise(make_instance(W, [(W, 1), (W + 2, 1000)],
                           [int(1.509*W)]*3 + [int(1.985*W)]*2, []),
             "conv branch B", do_restore=True)

    # 6. Long triples (d >= e)
    W = 160000
    exercise(make_instance(W, [(W, 1), (W + 100, 6)], [int(1.7*W)]*2, [int(2.8*W)]),
             "long triples", do_restore=True)

    print("Targeted calendars", sum(events.values()), "full restorations", restored, dict(sorted(events.items())))


def sample(trials):
    rng = Random(20261218)
    events = Counter()
    done = 0
    for _ in range(trials):
        e = rng.choice([5, 6, 7, 8, 9, 10, 12, 15])
        p_val = rng.choice([0, 0, 0, -1, 1, 2, 3, 5])
        if 3 * p_val + e < 0:
            p_val = 0
        p_plus = max(p_val, 0)
        W = 30000 * e + 18000 * p_plus + rng.randint(0, 2000)
        tot = 3 * p_val + e
        b = rng.randint(0, tot // 2)
        c = tot - 2 * b
        mode = rng.choice(["mixed", "middle", "near_2W", "short"])
        pairs_list = []
        for i in range(b):
            lb = (3 * W + e + i) // 2 + 1
            ub = (2 * (3 * W + e) - 2) // 3
            if mode == "middle":
                B = rng.randint(int(1.52 * W), int(1.98 * W))
            elif mode == "near_2W":
                B = rng.randint(int(1.95 * W), ub)
            elif mode == "short":
                B = rng.randint(lb, int(1.55 * W))
            else:
                band = rng.choice([0, 1, 2])
                B = (rng.randint(lb, int(1.51 * W)) if band == 0 else
                     rng.randint(int(1.515 * W), int(1.99 * W)) if band == 1 else
                     rng.randint(int(1.992 * W), ub))
            pairs_list.append(max(lb, min(ub, B)))
        pairs_list.sort()
        singles_list = sorted(
            rng.randint(max((2 * (3 * W + e + i + 1) + 1) // 3, int(2.2 * W)), 3 * W + e - 1)
            for i in range(c)
        )
        triples_spec = [(W, 1)]
        if rng.random() < 0.3:
            for _ in range(rng.randint(1, max(1, e - 1))):
                triples_spec.append((rng.randint(W + 4 * (e + p_plus), int(1.48 * W)), 1))
        if rng.random() < 0.3:
            triples_spec.append((W + rng.randint(1, 3 * e), rng.randint(1, 30)))
        try:
            dl = make_instance(W, triples_spec, pairs_list, singles_list, target_a=W - p_val)
        except AssertionError:
            continue
        T_act, dem = fast_mixed_horizon(dl)
        e_act = T_act - 3 * dl[0]
        a_act = sum(1 for x in dem if x == 3)
        if e_act < 5 or dl[0] < 30000 * e_act + 18000 * max(dl[0] - a_act, 0):
            continue
        cal, T, demands = construct_calendar(dl, events)
        audit_mixed(cal, demands, dl)
        events["a<W" if a_act < dl[0] else "a=W" if a_act == dl[0] else "a>W"] += 1
        done += 1
    print("Seeded calendars", done, dict(sorted(events.items())))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=8)
    args = parser.parse_args()
    if not __debug__ or args.trials < 0:
        parser.error("enable assertions and use a nonnegative trial count")
    targeted()
    sample(args.trials)
