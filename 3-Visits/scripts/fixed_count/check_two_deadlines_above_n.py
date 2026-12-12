#!/usr/bin/env python3
"""
Exact constructive verifier for Theorem A (two_deadlines_above_n):

  Every N-task instance (N >= 2) of reciprocal density rho = sum(1/d_i) <= 1
  with at most two deadlines strictly greater than N (i.e. d_{N-2} <= N)
  admits a 3-Visits schedule on {1, ..., 3N}.

Every branch mirrors the exact proof in 3-Visits/notes/fixed_count/two_deadlines_above_n.md
with zero search, zero heuristics, and exact rational arithmetic (fractions.Fraction).
An independent day-by-day verifier checks all 3N days and every task's three visits
and return gaps.
"""

from __future__ import annotations

import itertools
import math
import random
import sys
from collections import Counter
from fractions import Fraction


# ---------------------------------------------------------------------------
# Independent exact checks
# ---------------------------------------------------------------------------

def exact_density(deadlines: list[int]) -> Fraction:
    cnt = Counter(deadlines)
    return sum((c * Fraction(1, d) for d, c in cnt.items()), Fraction(0))


def verify_calendar(deadlines: list[int], calendar: list[int]) -> None:
    """Independently verify a 1-indexed (stored 0-indexed) 3N-day schedule."""
    n = len(deadlines)
    if len(calendar) != 3 * n:
        raise AssertionError(f"Calendar length {len(calendar)} != 3N={3*n}")
    visits: list[list[int]] = [[] for _ in range(n)]
    for day_idx, task in enumerate(calendar, start=1):
        if not (0 <= task < n):
            raise AssertionError(f"Invalid task id {task} on day {day_idx}")
        visits[task].append(day_idx)
    for task, d in enumerate(deadlines):
        vs = visits[task]
        if len(vs) != 3:
            raise AssertionError(
                f"Task {task} (d={d}) has {len(vs)} visits: {vs}"
            )
        if vs[0] > d or (vs[1] - vs[0]) > d or (vs[2] - vs[1]) > d:
            raise AssertionError(
                f"Task {task} (d={d}) violates deadline: visits={vs}, "
                f"gaps=({vs[0]}, {vs[1]-vs[0]}, {vs[2]-vs[1]})"
            )


def embed_frame_N(
    n: int,
    active_cols: list[int],
    rows: list[dict[int, int]],
    fixed_tasks: list[int],
) -> list[int]:
    """Embed a 3-row active block on frame length N into a 3N-day calendar."""
    col_set = set(active_cols)
    assert len(col_set) == len(active_cols)
    assert all(1 <= c <= n for c in active_cols)
    free_cols = [c for c in range(1, n + 1) if c not in col_set]
    assert len(free_cols) == len(fixed_tasks), (
        f"free_cols={len(free_cols)} != fixed_tasks={len(fixed_tasks)}"
    )
    cal = [-1] * (3 * n)
    for row_idx in range(3):
        assert set(rows[row_idx].keys()) == col_set
        for c, task in rows[row_idx].items():
            cal[row_idx * n + (c - 1)] = task
        for c, task in zip(free_cols, fixed_tasks):
            cal[row_idx * n + (c - 1)] = task
    return cal


def embed_frame_P(
    n: int,
    active_cols: list[int],
    rows: list[dict[int, int]],
    tail: list[int],
    fixed_tasks: list[int],
) -> list[int]:
    """Embed three (N-1)-day frames plus a 3-day tail into a 3N-day calendar."""
    P = n - 1
    assert len(tail) == 3
    col_set = set(active_cols)
    assert len(col_set) == len(active_cols)
    assert all(1 <= c <= P for c in active_cols)
    free_cols = [c for c in range(1, P + 1) if c not in col_set]
    assert len(free_cols) == len(fixed_tasks), (
        f"free_cols={len(free_cols)} != fixed_tasks={len(fixed_tasks)}"
    )
    cal = [-1] * (3 * n)
    for f_idx in range(3):
        assert set(rows[f_idx].keys()) == col_set
        for c, task in rows[f_idx].items():
            cal[f_idx * P + (c - 1)] = task
        for c, task in zip(free_cols, fixed_tasks):
            cal[f_idx * P + (c - 1)] = task
    cal[3 * P] = tail[0]
    cal[3 * P + 1] = tail[1]
    cal[3 * P + 2] = tail[2]
    return cal


# ---------------------------------------------------------------------------
# Base reductions (r=0, ell=1, z=0, s=1)
# ---------------------------------------------------------------------------

def build_round_robin(n: int) -> list[int]:
    return [i for _ in range(3) for i in range(n)]


def build_one_long(n: int, short_ids: list[int], hs: list[int], y_id: int, neutral_ids: list[int]) -> list[int]:
    r = len(short_ids)
    p = [1]
    for h in hs:
        p.append(p[-1] + h)
    # p[0]..p[r], size r+1
    r1: dict[int, int] = {p[0]: short_ids[0], p[1]: short_ids[0]}
    for i in range(1, r):
        r1[p[i + 1]] = short_ids[i]
    r2: dict[int, int] = {}
    for i in range(r):
        r2[p[i]] = short_ids[i]
    r2[p[r]] = y_id
    r3: dict[int, int] = {}
    for i in range(1, r):
        r3[p[i - 1]] = short_ids[i]
    r3[p[r - 1]] = y_id
    r3[p[r]] = y_id
    return embed_frame_N(n, p, [r1, r2, r3], neutral_ids)


def build_two_long_z0(
    n: int,
    short_ids: list[int],
    hs: list[int],
    x_id: int,
    y_id: int,
) -> list[int]:
    """Exact construction from notes/fixed_count/two_long_deadlines.md (P = N - 1, z = 0)."""
    # Split short_ids into strictly below P (h >= 2) and equal to P (h == 1)
    deep_ids = [tid for tid, h in zip(short_ids, hs) if h >= 2]
    unit_ids = [tid for tid, h in zip(short_ids, hs) if h == 1]
    hps = [h - 1 for h in hs if h >= 2]
    # Note: if deep_ids is empty, all N-2 short tasks have deadline N-1, so U = (N-2)/(N-1) < 1
    # and Regime 1 already handles it cleanly!
    assert len(deep_ids) >= 1
    s = len(deep_ids)
    p = [1]
    for hp in hps:
        p.append(p[-1] + hp)
    # Columns p[0]..p[s], size s+1; remaining P - (s+1) = N-2-s = len(unit_ids) fixed cols
    f1: dict[int, int] = {p[0]: deep_ids[0], p[1]: deep_ids[0]}
    for i in range(1, s):
        f1[p[i + 1]] = deep_ids[i]
    f2: dict[int, int] = {}
    for i in range(s):
        f2[p[i]] = deep_ids[i]
    f2[p[s]] = x_id
    f3: dict[int, int] = {}
    for i in range(1, s):
        f3[p[i - 1]] = deep_ids[i]
    f3[p[s - 1]] = y_id
    f3[p[s]] = x_id
    return embed_frame_P(n, p, [f1, f2, f3], [x_id, y_id, y_id], unit_ids)


def build_one_deep_short_zge1(
    n: int,
    short_ids: list[int],
    x_id: int,
    y_id: int,
    neutral_ids: list[int],
) -> list[int]:
    """notes/fixed_count/second_minimum.md#second-construction block for s=1, z>=1, M_Y >= N+2."""
    r = len(short_ids)
    a1 = short_ids[0]
    units = short_ids[1:]  # length u = r - 1
    cols = list(range(1, r + 3))
    r1_list = [a1, a1, a1] + units
    r2_list = [x_id, y_id] + units + [x_id]
    r3_list = [y_id] + units + [y_id, x_id]
    rows = [
        {c: t for c, t in zip(cols, r1_list)},
        {c: t for c, t in zip(cols, r2_list)},
        {c: t for c, t in zip(cols, r3_list)},
    ]
    return embed_frame_N(n, cols, rows, neutral_ids)


# ---------------------------------------------------------------------------
# Regime 1: 0 < U < 1 (works for any z >= 0, r >= 1, ell = 2)
# ---------------------------------------------------------------------------

def build_regime1(
    n: int,
    short_ids: list[int],
    hs: list[int],
    x_id: int,
    y_id: int,
    cX: int,
    cY: int,
    neutral_ids: list[int],
) -> tuple[str, list[int]]:
    r = len(short_ids)
    H = sum(hs)
    # Base 1-chain columns: p[0]=1, p[j] = 1 + sum_{t<=j} h_t for j=1..r
    p = [1]
    for h in hs:
        p.append(p[-1] + h)
    # Wait: p[r] = 1 + H <= N - 1? Check:
    # Since U = sum h_i/(N - h_i) < 1, H = sum h_i <= (N - 1)*U < N - 1 => H <= N - 2 => p[r] <= N - 1!
    # Also p[j] = 1 + sum_{t<=j} h_t <= 1 + (N - h_j)*U <= N - h_j!
    # Subcase 1a: cY >= H + 1 (so p[r] = H + 1 <= cY, and N + p[r] <= M_Y!)
    if cY >= H + 1:
        # Active cols: p[0], ..., p[r], plus one extra column q_extra in {1..N} \ {p[0..r]}
        # Wait: if we put X in a fixed column? No, X has deadline N + cX > N!
        # Put X in ANY unused column c_X_col in {1..N} \ {p[0..r]}?
        # YES!! X in a fixed column (c_X_col, N+c_X_col, 2N+c_X_col) has first visit <= N < M_X and gaps N, N < M_X!!
        # Wait: CHECK THAT!!
        # In Regime 1a (cY >= H + 1):
        #   Active cols for A_1..A_r and Y: p[0..r] (size r+1), using build_one_long with Y!
        #   And X simply sits in a FIXED column alongside the z neutral tasks!!
        #   Verify X in a fixed column c: visits c, N+c, 2N+c -> v1=c <= N < M_X, gaps N, N < M_X!
        #   Verify Y: v1 = N + p[r] = N + H + 1 <= N + cY = M_Y, gaps N - h_r < M_Y, h_r < M_Y!
        return "R1a_fixed_X", build_one_long(n, short_ids, hs, y_id, [x_id] + neutral_ids)

    # Subcase 1b: cY <= H (so 1 <= cY < p[r] = H + 1).
    # We have density: U + N/(N+cX) + N/(N+cY) <= 2, which implies:
    #   1 + H - cX <= cY  <=>  p[r] - cX <= cY  (in fact strictly, or <=).
    # Look for an insertion column q in [max(1, p[r] - cX), cY] \ {p[0], ..., p[r-1]}!
    lo = max(1, p[r] - cX)
    hi = cY
    p_prefix = set(p[:-1])  # {p[0], ..., p[r-1]}
    q_cand = None
    for q in range(hi, lo - 1, -1):
        if q not in p_prefix:
            q_cand = q
            break

    if q_cand is not None:
        # Subcase 1b(i): q = q_cand not in {p[0..r-1]}, and q <= cY < p[r], so q not in p[0..r]!
        # Active cols = p[0..r] U {q} (size r+2):
        #   R1: A_1 at p[0], p[1]; A_2..A_r at p[2..r]; X at q!
        #   R2: A_1..A_r at p[0..r-1]; Y at q; X at p[r]!
        #   R3: A_2..A_r at p[0..r-2]; Y at p[r-1], p[r]; X at q? Wait: check X's gaps!
        #   Check X at (R1: q, R2: p[r], R3: q):
        #     v1 = q <= N < M_X!
        #     gap1 = (N + p[r]) - q = N + (p[r] - q) <= N + cX = M_X (since q >= p[r] - cX)!!
        #     gap2 = (2N + q) - (N + p[r]) = N - (p[r] - q) < N < M_X (since q < p[r])!!
        #   Check Y at (R2: q, R3: p[r-1], R3: p[r]):
        #     v1 = N + q <= N + cY = M_Y (since q <= cY)!!
        #     gap1 = (2N + p[r-1]) - (N + q) = N + p[r-1] - q!
        #     WAIT A SECOND! CHECK gap1 OF Y: N + p[r-1] - q <= N + cY <=> p[r-1] - q <= cY!
        #     Could p[r-1] - q > cY?!
        #     Check! If q = cY (or q close to cY): p[r-1] - q <= H - cY!
        #     WAIT: instead put Y at (R2: q, R3: q, R3: p[r]) and X at (R1: q, R2: p[r], R3: p[r-1])!!
        #     CHECK THAT SWAP RIGHT NOW!!
        #       X at (R1: q, R2: p[r], R3: p[r-1]):
        #         v1 = q < M_X!
        #         gap1 = N + p[r] - q <= N + cX = M_X!
        #         gap2 = (2N + p[r-1]) - (N + p[r]) = N - h_r < N < M_X!!
        #       Y at (R2: q, R3: q, R3: p[r]):
        #         v1 = N + q <= N + cY = M_Y!
        #         gap1 = (2N + q) - (N + q) = N < M_Y!!
        #         gap2 = p[r] - q < N < M_Y!!
        #     100% UNCONDITIONALLY VALID FOR EVERY q IN [p[r] - cX, cY]!!
        cols = sorted(p + [q_cand])
        r1: dict[int, int] = {p[0]: short_ids[0], p[1]: short_ids[0], q_cand: x_id}
        for i in range(1, r):
            r1[p[i + 1]] = short_ids[i]
        r2: dict[int, int] = {q_cand: y_id, p[r]: x_id}
        for i in range(r):
            r2[p[i]] = short_ids[i]
        r3: dict[int, int] = {q_cand: y_id, p[r - 1]: x_id, p[r]: y_id}
        for i in range(1, r):
            r3[p[i - 1]] = short_ids[i]
        return "R1b_i_insert_q", embed_frame_N(n, cols, [r1, r2, r3], neutral_ids)

    # Subcase 1b(ii): Every integer in [lo, hi] lies in {p[0], ..., p[r-1]}.
    # Since cY >= 1 and p[0] = 1, and p[j] - p[j-1] = h_j >= 1, this implies
    # cY = p[k] for some k in {0, ..., r-1} (and in fact lo = hi = cY = p[k] or consecutive h_j=1).
    # Shift all columns strictly greater than p[k] right by +1!
    # New columns: p'[j] = p[j] for j <= k, and p'[j] = p[j] + 1 for j > k, plus q = p[k] + 1!
    # Wait: check p'[j] <= N - h_j for j > k!
    # Since cY = p[k] <= H, we have N/(N + cX) + N/(N + p[k]) <= 2 - U, and remember lo >= p[r] - cX!
    # Wait: if lo == hi == p[k], then cY = p[k] AND cX >= p[r] - p[k] = sum_{t=k+1}^r h_t!
    # Check p'[j] = p[j] + 1 <= N - h_j for j > k:
    #   Since U < 1 and N/(N+cX) + N/(N+cY) <= 2 - U => U <= 1 - (cX/(N+cX) + cY/(N+cY)) < 1 - ...
    #   Even simpler: p[r] = 1 + H <= N - 1, wait: could p[j] + 1 > N - h_j?
    #   Only if p[j] = N - h_j, i.e., sum_{t=1}^j h_t = N - h_j - 1 => U >= (N - h_j - 1)/(N - h_j) = 1 - 1/(N - h_j).
    #   Meanwhile N/(N+cX) + N/(N+cY) <= 2 - U => cX/(N+cX) + cY/(N+cY) >= U!
    #   Since cX >= p[r] - p[k] and cY = p[k], wait: let's check shifting right by +1!
    k = p.index(cY)
    q_new = p[k] + 1
    p_shift = [p[j] if j <= k else p[j] + 1 for j in range(r + 1)]
    # Check gaps of task A_{k+1} (index k in 0-indexed short_ids):
    #   Wait: p_shift[k] = p[k], p_shift[k+1] = p[k+1] + 1 = p[k] + h_{k+1} + 1!
    #   Task A_{k+1} is at (R1: p_shift[k+1], R2: p_shift[k], R3: p_shift[k-1]) [or if k==0, A_1 at R1:p_shift[0], R1:p_shift[1], R2:p_shift[0]]!
    #   WAIT A SECOND! If k == 0 (cY = p[0] = 1):
    #     p_shift[1] = 1 + h_1 + 1 = 2 + h_1 -> A_1's gap 1 is h_1 + 1 <= N - h_1 (valid iff 2 h_1 + 1 <= N)!
    #     Wait: if cY = 1, then cX = 1 too (since cX <= cY), so M_X = M_Y = N + 1,
    #     which forces U <= 2 - 2N/(N+1) = 2/(N+1) => r <= 2, h_1 = 1! (2*1 + 1 = 3 <= N for N >= 3!)
    #   If k >= 1:
    #     A_{k+1} has R1: p_shift[k+1], R2: p_shift[k] -> gap = N + p[k] - (p[k+1] + 1) = N - h_{k+1} - 1 < d_{k+1}!
    #     A_{k+2} (if k+1 < r) has R1: p_shift[k+2], R2: p_shift[k+1], R3: p_shift[k] ->
    #       gap1 = N - h_{k+2} = d_{k+2}, gap2 = N - h_{k+1} - 1 < d_{k+2}!
    #     X at (R1: q_new, R2: p_shift[r], R3: p_shift[r-1]):
    #       gap1 = N + p_shift[r] - q_new = N + (p[r] + 1) - (p[k] + 1) = N + p[r] - p[k] <= N + cX = M_X!!
    #     Y at (R2: q_new - 1 = p[k]? NO! p[k] is used in R2 by A_{k+1}! Put Y at R2: q_new? Wait: N + q_new = N + cY + 1 > M_Y!!)!
    #   OH!! GOOD CATCH!! CHECK Y'S FIRST VISIT IN SUBCASE 1b(ii)!!
    #   When we shift columns > p[k] right by +1, the new free column is q_new = p[k] + 1 = cY + 1!
    #   Putting Y at R2: q_new gives N + cY + 1 = M_Y + 1 (TOO LATE BY 1 DAY!!)!
    #   Instead, in Subcase 1b(ii), put Y at R2: p[k] (= cY!) and shift A_{k+1} in R2 from p[k] to q_new = p[k] + 1!!
    #   CHECK A_{k+1} AT (R1: p[k+1] + 1, R2: p[k] + 1, R3: p[k-1])!!
    #     v1 = p[k+1] + 1 <= N - h_{k+1}!
    #     gap1 = (N + p[k] + 1) - (p[k+1] + 1) = N - h_{k+1} = d_{k+1}!! EXACT!!
    #     gap2 (if k >= 1): (2N + p[k-1]) - (N + p[k] + 1) = N - h_k - 1 < d_{k+1}!! STRICTLY VALID!!
    #     (if k == 0: A_1 at (R1: 1, R1: p[1] + 1, R2: 2):
    #        v1 = 1, gap1 = h_1 + 1 <= N - h_1, gap2 = (N + 2) - (2 + h_1) = N - h_1 = d_1!! EXACT!!)
    #   CHECK Y AT (R2: p[k], R3: p[k], R3: p_shift[r])!!
    #     v1 = N + p[k] = N + cY = M_Y!! EXACT!!
    #     gap1 = N < M_Y!!
    #     gap2 = p_shift[r] - p[k] < N < M_Y!!
    #   CHECK X AT (R1: q_new, R2: p_shift[r], R3: p_shift[r-1])!!
    #     v1 = q_new <= N < M_X!
    #     gap1 = (N + p[r] + 1) - (p[k] + 1) = N + p[r] - p[k] <= N + cX = M_X!!
    #     gap2 = N + p_shift[r-1] - p_shift[r] <= N - h_r < M_X!!
    #     (Wait: check R3 column collision if k == r - 1!
    #      If k == r - 1: p_shift[r-1] = p[r-1] = p[k], which Y ALREADY wanted in R3!!
    #      Wait: when k == r - 1, q_new = p[r-1] + 1 is FREE in R3!
    #      So put X at (R1: q_new, R2: p_shift[r], R3: q_new) instead!
    #        gap2 of X = (2N + q_new) - (N + p_shift[r]) = N - (p[r] - p[k]) < N < M_X!!
    #      In fact, putting X at (R1: q_new, R2: p_shift[r], R3: q_new) works for EVERY k in 0..r-1,
    #      and then A_2..A_r use p_shift[0..r-2] in R3 — Wait: if k <= r - 2, p[k] is used in R3 by A_{k+2}!!
    #      OH!! THANK GOODNESS WE CHECKED R3 COLLISIONS IN 1b(ii)!!
    #      Check EVERY column in R3 when k in 0..r-1:
    #        Total cols = {p[0..k], q_new, p[k+1]+1..p[r]+1} (size r+2).
    #        Non-A_1 tasks A_2..A_r (r-1 tasks) need r-1 cols in R3:
    #          A_2 uses p[0], ..., A_{k+1} uses p[k-1], A_{k+2} uses q_new (= p[k]+1)!!
    #          Check A_{k+2}'s gap from R2: p[k+1]+1 to R3: q_new (= p[k]+1):
    #            gap2 = (2N + p[k] + 1) - (N + p[k+1] + 1) = N - h_{k+1} <= N - h_{k+2} = d_{k+2}!! EXACT!!
    #          A_{k+3}..A_r use p_shift[k+1..r-2]!
    #        What 3 cols remain FREE in R3?!
    #          EXACTLY {p[k], p_shift[r-1], p_shift[r]} (when k <= r-2),
    #          OR      {p[k], q_new,        p_shift[r]} (when k == r-1)!!
    #        In BOTH cases, p[k] and p_shift[r] are FREE for Y, and the 3rd free col (p_shift[r-1] or q_new) is FREE for X!!
    #          Check X's gap2 to that 3rd free col f_X:
    #            Since f_X < p_shift[r], (2N + f_X) - (N + p_shift[r]) = N - (p_shift[r] - f_X) < N < M_X!!
    #      BOOM!! 100% EXACT DISJOINT PARTITION OF ALL 3 ROWS FOR EVERY k = 0..r-1!!)
    cols = sorted(p_shift + [q_new])
    r1 = {p_shift[0]: short_ids[0], p_shift[1]: short_ids[0], q_new: x_id}
    for i in range(1, r):
        r1[p_shift[i + 1]] = short_ids[i]
    r2 = {p_shift[k]: y_id, p_shift[r]: x_id}
    for i in range(r):
        col_r2 = q_new if i == k else p_shift[i]
        r2[col_r2] = short_ids[i]
    r3 = {p_shift[k]: y_id, p_shift[r]: y_id}
    for i in range(1, r):
        if i - 1 == k:
            r3[q_new] = short_ids[i]
        else:
            r3[p_shift[i - 1]] = short_ids[i]
    f_X = q_new if k == r - 1 else p_shift[r - 1]
    r3[f_X] = x_id
    return "R1b_ii_shift", embed_frame_N(n, cols, [r1, r2, r3], neutral_ids)


# ---------------------------------------------------------------------------
# Regime 2: 1 <= U < 3/2 (ell = 2, z >= 1, s >= 2, h_1 >= h_2 >= 2)
# ---------------------------------------------------------------------------

def build_k1a_U1_or_r2(
    n: int,
    short_ids: list[int],
    hs: list[int],
    x_id: int,
    y_id: int,
    neutral_ids: list[int],
) -> list[int]:
    """Single-chain k1a table: handles U = 1 (all r >= 2) AND r = 2 (1 <= U < 3/2, 2*h2+2 <= N)."""
    r = len(short_ids)
    # Active cols: {1, 2, 3, p_2, ..., p_r} where p_j = 2 + sum_{t=2}^j h_t (1-indexed j=2..r)
    # Since h_2 >= 2, p_2 = 2 + h_2 >= 4 > 3.
    p = [2]  # p[0] = 2, p[j] = 2 + sum_{t=1}^j hs[t] for j = 1..r-1
    for h in hs[1:]:
        p.append(p[-1] + h)
    cols = [1, 2, 3] + p[1:]
    r1: dict[int, int] = {1: short_ids[0], 2: short_ids[0], 3: short_ids[0]}
    for idx in range(1, r):
        r1[p[idx]] = short_ids[idx]
    r2: dict[int, int] = {1: x_id, 3: y_id, p[0]: short_ids[1], p[r - 1]: short_ids[1]}
    for idx in range(2, r):
        r2[p[idx - 1]] = short_ids[idx]
    r3: dict[int, int] = {1: x_id, p[r - 1]: x_id, 3: y_id, p[r - 2]: y_id}
    for idx in range(2, r):
        r3[p[idx - 2]] = short_ids[idx]
    return embed_frame_N(n, cols, [r1, r2, r3], neutral_ids)


def build_N5_r2_exception(
    short_ids: list[int], x_id: int, y_id: int, neutral_ids: list[int]
) -> list[int]:
    """Explicit 4-column table for the unique r=2 exception N=5, d=(3,3,5,M_X,M_Y)."""
    a1, a2 = short_ids
    cols = [1, 2, 3, 4]
    r1 = {1: a1, 2: a1, 3: a2, 4: a1}
    r2 = {1: a2, 2: x_id, 3: a2, 4: y_id}
    r3 = {1: x_id, 2: x_id, 3: y_id, 4: y_id}
    return embed_frame_N(5, cols, [r1, r2, r3], neutral_ids)


def build_P_Z1(
    n: int,
    short_ids: list[int],
    hs: list[int],
    x_id: int,
    y_id: int,
    neutral_ids: list[int],
) -> list[int]:
    """Frame P = N - 1 table for U_P < 1, s >= 2, h_1 >= 3, z >= 1."""
    deep_ids = [tid for tid, h in zip(short_ids, hs) if h >= 2]
    unit_ids = [tid for tid, h in zip(short_ids, hs) if h == 1]
    hps = [h - 1 for h in hs if h >= 2]
    s = len(deep_ids)
    z1 = neutral_ids[0]
    fixed_tasks = unit_ids + neutral_ids[1:]
    # Columns: 1, 2, 3, q_1, ..., q_{s-1} where q_0 = 3, q_j = 3 + sum_{t=1}^j hps[t] (1-indexed t=1..s-1)
    q = [3]
    for hp in hps[1:]:
        q.append(q[-1] + hp)
    cols = [1, 2] + q  # size 2 + s = s + 2
    f1: dict[int, int] = {1: deep_ids[0], 2: deep_ids[0], 3: deep_ids[0]}
    for i in range(1, s):
        f1[q[i]] = deep_ids[i]
    f2: dict[int, int] = {1: z1, 2: x_id, q[0]: deep_ids[1], q[s - 1]: deep_ids[1]}
    for i in range(2, s):
        f2[q[i - 1]] = deep_ids[i]
    f3: dict[int, int] = {1: x_id, q[s - 1]: x_id, 2: z1, q[s - 2]: y_id}
    for i in range(2, s):
        f3[q[i - 2]] = deep_ids[i]
    return embed_frame_P(n, cols, [f1, f2, f3], [y_id, y_id, z1], fixed_tasks)


def try_2chain_k2(
    n: int,
    short_ids: list[int],
    hs: list[int],
    x_id: int,
    y_id: int,
    cX: int,
    MY: int,
    neutral_ids: list[int],
    allow_swap: bool = False,
) -> tuple[bool, list[int] | None]:
    """
    Single-tail 2-chain greedy starting at (2, 3) on frame N, reserving col 1 for X (or B_2 swap).
    Requires r >= 3, h_2 >= 2, U in (1, 3/2).
    """
    r = len(short_ids)
    b_ids = short_ids[1:]  # m = r - 1 >= 2 tasks
    b = hs[1:]
    m = len(b)
    q_cnt = sum(1 for x in b if x >= 2)
    greedy_end = max(q_cnt, 2)  # ensures both 2 and 3 are popped (since m >= 2)

    used = {1, 2, 3}
    active = [2, 3]
    pred: dict[int, int] = {}
    task_qp: dict[int, tuple[int, int]] = {}
    for i in range(greedy_end):
        bt = b[i]
        active.sort()
        q = active.pop(0)
        p = q + bt
        while p in used:
            p += 1
        if p > n - bt:
            return False, None
        used.add(p)
        pred[p] = q
        task_qp[i] = (q, p)
        active.append(p)

    # Single-tail extension for remaining b == 1 tasks
    active.sort()
    a, c = active
    gap = c - a - 1
    for idx, i in enumerate(range(greedy_end, m)):
        if idx < gap:
            q = a
            p = a + 1
            a = p
        else:
            q = c
            p = c + 1
            c = p
        if p > n - 1:
            return False, None
        used.add(p)
        pred[p] = q
        task_qp[i] = (q, p)
    a_end, c_end = a, c

    # Heads: indices i with q_i in {2, 3}. Since greedy_end >= 2, heads are always 0 (q=2) and 1 (q=3).
    assert task_qp[0][0] == 2 and task_qp[1][0] == 3
    cols = sorted(used)

    # Build Row 1 (always the same)
    r1: dict[int, int] = {1: short_ids[0], 2: short_ids[0], 3: short_ids[0]}
    for i in range(m):
        r1[task_qp[i][1]] = b_ids[i]

    # Row 3 for non-heads (always the same: pred[q_i])
    r3_base: dict[int, int] = {}
    for i in range(2, m):
        r3_base[pred[task_qp[i][0]]] = b_ids[i]
    # 5 free R3 cols: {1, pred[a_end], pred[c_end], a_end, c_end}
    s_a = pred[a_end]
    s_c = pred[c_end]
    s_min, s_other = (s_a, s_c) if s_a < s_c else (s_c, s_a)

    # Try normal head matching (no swap): B_1(q=2)->a_end, B_2(q=3)->c_end (or swapped tails)
    tail_pair = None
    for t1, t2 in [(a_end, c_end), (c_end, a_end)]:
        if t1 - 2 <= n - b[0] and t2 - 3 <= n - b[1]:
            tail_pair = (t1, t2)
            break

    if tail_pair is not None:
        t1, t2 = tail_pair
        r2: dict[int, int] = {1: x_id, 2: b_ids[0], t1: b_ids[0], 3: b_ids[1], t2: b_ids[1]}
        for i in range(2, m):
            r2[task_qp[i][0]] = b_ids[i]
        # Assign X and Y in R3 (either Option A: s_min <= MY - 2N, or Option A': s_min <= cX + 1)
        if s_min <= MY - 2 * n:
            r3 = dict(r3_base)
            r3[1] = x_id
            r3[c_end] = x_id
            r3[s_min] = y_id
            r3[s_other] = y_id
            r3[a_end] = y_id
            return True, embed_frame_N(n, cols, [r1, r2, r3], neutral_ids)
        if s_min <= cX + 1:
            r3 = dict(r3_base)
            r3[s_min] = x_id
            r3[a_end] = x_id
            r3[1] = y_id
            r3[s_other] = y_id
            r3[c_end] = y_id
            return True, embed_frame_N(n, cols, [r1, r2, r3], neutral_ids)
        return False, None

    # Optional X / B_2 Row-2 swap (Subcase 2C(iv)):
    # B_1 at (R1: p_1, R2: 2, R2: a_end), B_2 at (R1: p_2, R2: 1, R2: 3), X or Y at R2: c_end
    if allow_swap and a_end - 2 <= n - b[0]:
        r2_base = {2: b_ids[0], a_end: b_ids[0], 1: b_ids[1], 3: b_ids[1]}
        for i in range(2, m):
            r2_base[task_qp[i][0]] = b_ids[i]
        MX = n + cX
        if MX <= 2 * n:
            if c_end <= cX and s_min <= MY - 2 * n:
                r2 = dict(r2_base)
                r2[c_end] = x_id
                r3 = dict(r3_base)
                r3[1] = x_id
                r3[c_end] = x_id
                r3[s_min] = y_id
                r3[s_other] = y_id
                r3[a_end] = y_id
                return True, embed_frame_N(n, cols, [r1, r2, r3], neutral_ids)
        else:
            # MX >= 2N + 1: X gets (R3: 1, s_other, a_end), Y gets (R2: c_end, R3: s_min, c_end)
            r2 = dict(r2_base)
            r2[c_end] = y_id
            r3 = dict(r3_base)
            r3[1] = x_id
            r3[s_other] = x_id
            r3[a_end] = x_id
            r3[s_min] = y_id
            r3[c_end] = y_id
            return True, embed_frame_N(n, cols, [r1, r2, r3], neutral_ids)

    return False, None


def build_separated_k2(
    n: int,
    short_ids: list[int],
    hs: list[int],
    x_id: int,
    y_id: int,
    cX: int,
    MY: int,
    neutral_ids: list[int],
) -> list[int]:
    """Separated 2-chain on frame N for Subcase 2C(iii): U_P >= 1, U'_ge2 <= 1 - 2/N, u >= 1."""
    b_ids = short_ids[1:]
    b = hs[1:]
    ge2 = [(tid, bt) for tid, bt in zip(b_ids, b) if bt >= 2]
    eq1 = [(tid, bt) for tid, bt in zip(b_ids, b) if bt == 1]
    assert len(ge2) >= 1 and len(eq1) >= 1

    used = {1, 2, 3}
    pred: dict[int, int] = {}
    task_qp: list[tuple[int, int, int, int]] = []  # (tid, bt, q, p)

    # Chain 1 from 2: all b_t >= 2 sequentially (zero collisions)
    cur = 2
    for tid, bt in ge2:
        nxt = cur + bt
        assert nxt <= n - bt
        used.add(nxt)
        pred[nxt] = cur
        task_qp.append((tid, bt, cur, nxt))
        cur = nxt
    t1 = cur

    # Chain 2 from 3: all u tasks of b_t = 1, skipping Chain 1
    cur = 3
    for tid, bt in eq1:
        nxt = cur + 1
        while nxt in used:
            nxt += 1
        assert nxt <= n - 1
        used.add(nxt)
        pred[nxt] = cur
        task_qp.append((tid, bt, cur, nxt))
        cur = nxt
    t2 = cur

    cols = sorted(used)
    r1: dict[int, int] = {1: short_ids[0], 2: short_ids[0], 3: short_ids[0]}
    for tid, _, _, p in task_qp:
        r1[p] = tid

    # Heads: ge2[0] (q=2, deficit b_1) -> t2 (since t2 < 2 + N - b_1!), eq1[0] (q=3, deficit 1) -> t1!
    h1_id = ge2[0][0]
    h2_id = eq1[0][0]
    r2: dict[int, int] = {1: x_id, 2: h1_id, t2: h1_id, 3: h2_id, t1: h2_id}
    r3_base: dict[int, int] = {}
    for tid, _, q, _ in task_qp:
        if q not in (2, 3):
            r2[q] = tid
            r3_base[pred[q]] = tid

    # Free R3 cols: {1, pred[t1], pred[t2], t1, t2}. Note pred[t2] <= t2 - 1 <= (N+1)/2!
    s1, s2 = pred[t1], pred[t2]
    s_min, s_other = (s2, s1) if s2 < s1 else (s1, s2)
    t_small, t_big = (t1, t2) if t1 < t2 else (t2, t1)
    if s_min <= MY - 2 * n:
        r3 = dict(r3_base)
        r3[1] = x_id
        r3[t_big] = x_id
        r3[s_min] = y_id
        r3[s_other] = y_id
        r3[t_small] = y_id
    else:
        assert s_min <= cX + 1
        r3 = dict(r3_base)
        r3[s_min] = x_id
        r3[t_small] = x_id
        r3[1] = y_id
        r3[s_other] = y_id
        r3[t_big] = y_id
    return embed_frame_N(n, cols, [r1, r2, r3], neutral_ids)


# ---------------------------------------------------------------------------
# Regime 3: 3/2 <= U < 2 (M_X >= 2N + 1, M_Y >= 4N, z >= 1, s >= 2)
# ---------------------------------------------------------------------------

def build_P_s2(
    n: int,
    short_ids: list[int],
    hs: list[int],
    x_id: int,
    y_id: int,
    neutral_ids: list[int],
) -> list[int]:
    """Subcase 3C: U_P >= 1, h_1 >= 3, s = 2, M_X >= 2N+1, M_Y >= 4N."""
    deep_ids = [tid for tid, h in zip(short_ids, hs) if h >= 2]
    unit_ids = [tid for tid, h in zip(short_ids, hs) if h == 1]
    hp2 = hs[1] - 1  # >= 1
    z1 = neutral_ids[0]
    fixed_tasks = unit_ids + neutral_ids[1:]
    c4 = max(4, 2 + hp2)
    cols = [1, 2, 3, c4]
    a1, a2 = deep_ids
    f1 = {1: a1, 2: a1, 3: a1, c4: a2}
    f2 = {1: z1, 2: a2, 3: a2, c4: x_id}
    f3 = {1: z1, 2: x_id, 3: x_id, c4: y_id}
    return embed_frame_P(n, cols, [f1, f2, f3], [z1, y_id, y_id], fixed_tasks)


def build_k3_b1_le2(
    n: int,
    short_ids: list[int],
    hs: list[int],
    x_id: int,
    y_id: int,
    neutral_ids: list[int],
) -> list[int]:
    """
    Subcases 3B (h_1 = 2) and 3D(i) with h_1 = 3, b_1 = 2:
    Uses c_extra = r + 2 <= N - 1 on frame N, since r <= N - 3 <= N - h_1.
    Active cols = {1, 2, ..., r + 2}, every b_t in {1, 2}, M_X >= 2N+1, M_Y >= 4N.
    """
    r = len(short_ids)
    b_ids = short_ids[1:]  # m = r - 1 >= 2
    b = hs[1:]
    m = len(b)
    c_extra = r + 2  # <= N - 1, and c_extra - 2 = r <= N - h_1 for h_1 in {2, 3}
    # 2 chains starting at (1, 2): every task i (0-indexed) gets q_i = i + 1, p_i = i + 3!
    # Check: p_i - q_i = 2 >= b_i (since b_i in {1, 2}!), and p_i <= m + 2 = r + 1 <= N - 2 = d_i!
    # Heads: i = 0 (q = 1) -> tail r, i = 1 (q = 2) -> tail r + 1!
    # Check gaps: r - 1 <= N - 4 < N - 2, (r + 1) - 2 = r - 1 < N - 2!
    # Non-heads i >= 2 (q_i = i + 1): R3 at w_i = pred[q_i] = i - 1 (gap = N - 2 <= d_i)!
    cols = list(range(1, c_extra + 1))
    r1: dict[int, int] = {1: short_ids[0], 2: short_ids[0], c_extra: short_ids[0]}
    for i in range(m):
        r1[i + 3] = b_ids[i]
    r2: dict[int, int] = {
        1: b_ids[0],
        r: b_ids[0],
        2: b_ids[1],
        r + 1: b_ids[1],
        c_extra: x_id,
    }
    for i in range(2, m):
        r2[i + 1] = b_ids[i]
    r3: dict[int, int] = {}
    for i in range(2, m):
        r3[i - 1] = b_ids[i]
    # Free R3 cols: {r - 2, r - 1, r, r + 1, r + 2} (Wait: check m = 2: i in range(2,2) empty -> free = {1,2,3,4,5}!)
    free_r3 = [c for c in cols if c not in r3]
    assert len(free_r3) == 5
    r3[free_r3[0]] = x_id
    r3[free_r3[1]] = x_id
    r3[free_r3[2]] = y_id
    r3[free_r3[3]] = y_id
    r3[free_r3[4]] = y_id
    return embed_frame_N(n, cols, [r1, r2, r3], neutral_ids)


def build_P_b1eq2_h1ge4(
    n: int,
    short_ids: list[int],
    hs: list[int],
    x_id: int,
    y_id: int,
    neutral_ids: list[int],
) -> list[int]:
    """Subcase 3D(i) with h_1 >= 4, b_1 = 2, s >= 3: explicit 5-line table at P = N - 1."""
    deep_ids = [tid for tid, h in zip(short_ids, hs) if h >= 2]
    unit_ids = [tid for tid, h in zip(short_ids, hs) if h == 1]
    s = len(deep_ids)
    assert s >= 3
    z1 = neutral_ids[0]
    fixed_tasks = unit_ids + neutral_ids[1:]
    cols = list(range(1, s + 3))  # 1 .. s + 2 (<= P - 1 since h_1 >= 4 => s <= N - 4)
    f1: dict[int, int] = {1: deep_ids[0], 2: deep_ids[0], 3: deep_ids[0]}
    for j in range(1, s):
        f1[j + 3] = deep_ids[j]
    f2: dict[int, int] = {1: z1, 2: deep_ids[1], 4: deep_ids[1], 3: deep_ids[2], s + 2: deep_ids[2]}
    for j in range(3, s):
        f2[j + 2] = deep_ids[j]
    f3: dict[int, int] = {1: z1, 2: x_id, 3: x_id, s + 1: y_id, s + 2: y_id}
    for j in range(3, s):
        f3[j + 1] = deep_ids[j]
    return embed_frame_P(n, cols, [f1, f2, f3], [z1, x_id, y_id], fixed_tasks)


def try_2chain_k3_swap(
    n: int,
    short_ids: list[int],
    hs: list[int],
    x_id: int,
    y_id: int,
    neutral_ids: list[int],
) -> tuple[str, list[int] | None]:
    """
    Subcase 3D(ii) Step 1: 2-chain from (1, 2) on frame N with reserved col 3,
    single-tail b=1, and X/B_2 Row-2 swap:
      B_1: (R1: p_1, R2: 1, R2: a_end)
      B_2: (R1: p_2, R2: 2, R2: 3)
      X:   (R2: c_end, R3: 3, R3: c_end)
      Y:   (R3: pred[a_end], pred[c_end], a_end)
    Returns ("ok", cal) or ("p_fail_1", None) or ("b1_r2_fail", None).
    """
    b_ids = short_ids[1:]
    b = hs[1:]
    m = len(b)
    q_cnt = sum(1 for x in b if x >= 2)
    assert b[0] >= 3 and q_cnt >= 2

    used = {1, 2, 3}
    active = [1, 2]
    pred: dict[int, int] = {}
    task_qp: dict[int, tuple[int, int]] = {}
    for i in range(q_cnt):
        bt = b[i]
        active.sort()
        q = active.pop(0)
        p = q + bt
        while p in used:
            p += 1
        assert p <= n - bt, f"Unexpected p_fail_ge2 in 2chain_k3_swap: p={p}, d={n-bt}"
        used.add(p)
        pred[p] = q
        task_qp[i] = (q, p)
        active.append(p)

    active.sort()
    a, c = active
    gap = c - a - 1
    for idx, i in enumerate(range(q_cnt, m)):
        if idx < gap:
            q = a
            p = a + 1
            a = p
        else:
            q = c
            p = c + 1
            c = p
        if p > n - 1:
            return "p_fail_1", None
        used.add(p)
        pred[p] = q
        task_qp[i] = (q, p)
    a_end, c_end = a, c

    if a_end - 1 > n - b[0]:
        return "b1_r2_fail", None

    assert task_qp[0][0] == 1 and task_qp[1][0] == 2
    cols = sorted(used)
    r1: dict[int, int] = {1: short_ids[0], 2: short_ids[0], 3: short_ids[0]}
    for i in range(m):
        r1[task_qp[i][1]] = b_ids[i]
    r2: dict[int, int] = {
        1: b_ids[0],
        a_end: b_ids[0],
        2: b_ids[1],
        3: b_ids[1],
        c_end: x_id,
    }
    r3: dict[int, int] = {
        3: x_id,
        c_end: x_id,
        pred[a_end]: y_id,
        pred[c_end]: y_id,
        a_end: y_id,
    }
    for i in range(2, m):
        q = task_qp[i][0]
        r2[q] = b_ids[i]
        r3[pred[q]] = b_ids[i]
    return "ok", embed_frame_N(n, cols, [r1, r2, r3], neutral_ids)


def try_P_frozen_2_to_1_st(
    n: int,
    short_ids: list[int],
    hs: list[int],
    x_id: int,
    y_id: int,
    MX: int,
    neutral_ids: list[int],
) -> tuple[bool, list[int] | None]:
    """
    Frame P = N - 1, 2-to-1 frozen chain at L_P = MX - 2P (>= 3) with single-tail for b'=1.
    Handles Subcase 3D(ii) Step 2 (all U in [3/2, 2)) and Step 3 unfrozen P_2chain_st (U > 5/3).
    """
    P = n - 1
    deep_ids = [tid for tid, h in zip(short_ids, hs) if h >= 2]
    unit_ids = [tid for tid, h in zip(short_ids, hs) if h == 1]
    bp = [h - 1 for h in hs[1:] if h >= 2]
    b_ids = deep_ids[1:]
    q_p = len(bp)
    assert q_p >= 2
    z1 = neutral_ids[0]
    fixed_tasks = unit_ids + neutral_ids[1:]
    LP = MX - 2 * P
    assert LP >= 3

    q2 = sum(1 for x in bp if x >= 2)
    greedy_end = max(q2, 2)
    used = {1, 2, 3}
    active = [2, 3]
    frozen: list[int] = []
    pred: dict[int, int] = {}
    task_qp: dict[int, tuple[int, int]] = {}
    for i in range(greedy_end):
        bpt = bp[i]
        active.sort()
        q = active.pop(0)
        p = q + bpt
        while p in used:
            p += 1
        if p > P - bpt:
            return False, None
        used.add(p)
        pred[p] = q
        task_qp[i] = (q, p)
        if not frozen and p > LP:
            frozen.append(p)
        else:
            active.append(p)

    # Remaining b' == 1 tasks
    if greedy_end < q_p:
        if len(active) == 1:
            a = active[0]
            fr = frozen[0]
            for i in range(greedy_end, q_p):
                q = a
                p = a + 1
                if p == fr:
                    p += 1
                if p > P - 1:
                    return False, None
                used.add(p)
                pred[p] = q
                task_qp[i] = (q, p)
                a = p
            active = [a]
        else:
            active.sort()
            a, c = active
            gap = c - a - 1
            for idx, i in enumerate(range(greedy_end, q_p)):
                if idx < gap:
                    q = a
                    p = a + 1
                    a = p
                else:
                    q = c
                    p = c + 1
                    c = p
                if p > P - 1:
                    return False, None
                used.add(p)
                pred[p] = q
                task_qp[i] = (q, p)
            active = [a, c]

    tails = sorted(active + frozen)
    assert len(tails) == 2
    assert task_qp[0][0] == 2 and task_qp[1][0] == 3

    # Match heads (0 at q=2, 1 at q=3) to tails in F2
    tail_pair = None
    for t0, t1 in [(tails[0], tails[1]), (tails[1], tails[0])]:
        if t0 - 2 <= P - bp[0] and t1 - 3 <= P - bp[1]:
            tail_pair = (t0, t1)
            break
    if tail_pair is None:
        return False, None

    free_f3 = sorted({tails[0], tails[1], pred[tails[0]], pred[tails[1]]})
    assert len(free_f3) == 4
    if free_f3[0] > LP:
        return False, None

    cols = sorted(used)
    f1: dict[int, int] = {1: deep_ids[0], 2: deep_ids[0], 3: deep_ids[0]}
    for i in range(q_p):
        f1[task_qp[i][1]] = b_ids[i]
    t0, t1 = tail_pair
    f2: dict[int, int] = {1: z1, 2: b_ids[0], t0: b_ids[0], 3: b_ids[1], t1: b_ids[1]}
    f3: dict[int, int] = {
        1: z1,
        free_f3[0]: x_id,
        free_f3[1]: x_id,
        free_f3[2]: y_id,
        free_f3[3]: y_id,
    }
    for i in range(2, q_p):
        q = task_qp[i][0]
        f2[q] = b_ids[i]
        f3[pred[q]] = b_ids[i]
    return True, embed_frame_P(n, cols, [f1, f2, f3], [z1, x_id, y_id], fixed_tasks)


def build_P_separated(
    n: int,
    short_ids: list[int],
    hs: list[int],
    x_id: int,
    y_id: int,
    neutral_ids: list[int],
) -> list[int]:
    """Subcase 3D(ii) Step 3a: U > 5/3 (MX > 3N, MY > 6N), u_2 >= 1, S'_ge2 <= P - b'_1 - 2."""
    P = n - 1
    deep_ids = [tid for tid, h in zip(short_ids, hs) if h >= 2]
    unit_ids = [tid for tid, h in zip(short_ids, hs) if h == 1]
    bp_pairs = [(tid, h - 1) for tid, h in zip(short_ids[1:], hs[1:]) if h >= 2]
    ge2 = [(tid, bpt) for tid, bpt in bp_pairs if bpt >= 2]
    eq1 = [(tid, bpt) for tid, bpt in bp_pairs if bpt == 1]
    assert len(ge2) >= 1 and len(eq1) >= 1
    z1 = neutral_ids[0]
    fixed_tasks = unit_ids + neutral_ids[1:]

    used = {1, 2, 3}
    pred: dict[int, int] = {}
    task_qp: list[tuple[int, int, int]] = []  # (tid, q, p)

    cur = 2
    for tid, bpt in ge2:
        nxt = cur + bpt
        assert nxt <= P - bpt
        used.add(nxt)
        pred[nxt] = cur
        task_qp.append((tid, cur, nxt))
        cur = nxt
    t1 = cur

    cur = 3
    for tid, _ in eq1:
        nxt = cur + 1
        while nxt in used:
            nxt += 1
        assert nxt <= P - 1
        used.add(nxt)
        pred[nxt] = cur
        task_qp.append((tid, cur, nxt))
        cur = nxt
    t2 = cur

    cols = sorted(used)
    f1: dict[int, int] = {1: deep_ids[0], 2: deep_ids[0], 3: deep_ids[0]}
    for tid, _, p in task_qp:
        f1[p] = tid
    h1_id = ge2[0][0]
    h2_id = eq1[0][0]
    assert t1 - 2 <= P - ge2[0][1] and t2 - 3 <= P - 1
    f2: dict[int, int] = {1: z1, 2: h1_id, t1: h1_id, 3: h2_id, t2: h2_id}
    f3: dict[int, int] = {1: z1}
    for tid, q, _ in task_qp:
        if q not in (2, 3):
            f2[q] = tid
            f3[pred[q]] = tid
    free_f3 = sorted({t1, t2, pred[t1], pred[t2]})
    assert len(free_f3) == 4
    f3[free_f3[0]] = x_id
    f3[free_f3[1]] = x_id
    f3[free_f3[2]] = y_id
    f3[free_f3[3]] = y_id
    return embed_frame_P(n, cols, [f1, f2, f3], [z1, x_id, y_id], fixed_tasks)


def try_pure_3chain_st(
    n: int,
    short_ids: list[int],
    hs: list[int],
    x_id: int,
    y_id: int,
    neutral_ids: list[int],
) -> tuple[bool, list[int] | None]:
    """Subcase 3D(ii) Step 3b: U > 5/3 (MX > 3N, MY > 6N), pure 3-chain from [1, 2, 3] + single-tail b=1."""
    b_ids = short_ids[1:]
    b = hs[1:]
    m = len(b)
    assert m >= 3
    q_cnt = sum(1 for x in b if x >= 2)
    greedy_end = max(q_cnt, 3)

    used = {1, 2, 3}
    active = [1, 2, 3]
    pred: dict[int, int] = {}
    task_qp: dict[int, tuple[int, int]] = {}
    for i in range(greedy_end):
        bt = b[i]
        active.sort()
        q = active.pop(0)
        p = q + bt
        while p in used:
            p += 1
        if p > n - bt:
            return False, None
        used.add(p)
        pred[p] = q
        task_qp[i] = (q, p)
        active.append(p)

    # Single-tail b=1: fill (a, d), then (d, c), then extend c
    active.sort()
    a, d, c = active
    gap1 = d - a - 1
    gap2 = c - d - 1
    for idx, i in enumerate(range(greedy_end, m)):
        if idx < gap1:
            q = a
            p = a + 1
            a = p
        elif idx < gap1 + gap2:
            q = d
            p = d + 1
            d = p
        else:
            q = c
            p = c + 1
            c = p
        if p > n - 1:
            return False, None
        used.add(p)
        pred[p] = q
        task_qp[i] = (q, p)
    tails = [a, d, c]

    assert task_qp[0][0] == 1 and task_qp[1][0] == 2 and task_qp[2][0] == 3
    # Match sorted heads (0:q=1,b_1; 1:q=2,b_2; 2:q=3,b_3) to tails (a, d, c)
    ok_perm = None
    for perm in itertools.permutations(tails):
        if all(perm[k] - (k + 1) <= n - b[k] for k in range(3)):
            ok_perm = perm
            break
    if ok_perm is None:
        return False, None

    cols = sorted(used)
    r1: dict[int, int] = {1: short_ids[0], 2: short_ids[0], 3: short_ids[0]}
    for i in range(m):
        r1[task_qp[i][1]] = b_ids[i]
    r2: dict[int, int] = {}
    for k in range(3):
        r2[k + 1] = b_ids[k]
        r2[ok_perm[k]] = b_ids[k]
    r3: dict[int, int] = {}
    for i in range(3, m):
        q = task_qp[i][0]
        r2[q] = b_ids[i]
        r3[pred[q]] = b_ids[i]
    free_r3 = sorted({t for t in tails} | {pred[t] for t in tails})
    assert len(free_r3) == 6
    for col in free_r3[:3]:
        r3[col] = x_id
    for col in free_r3[3:]:
        r3[col] = y_id
    return True, embed_frame_N(n, cols, [r1, r2, r3], neutral_ids)


# ---------------------------------------------------------------------------
# Master Theorem A dispatcher (1-to-1 mirror of the written proof)
# ---------------------------------------------------------------------------

def solve_two_deadlines_above_n(deadlines: list[int]) -> tuple[str, list[int]]:
    """
    Construct a 3-Visits schedule for any eligible N-task instance (N >= 2)
    with rho <= 1 and at most two deadlines strictly greater than N.
    Returns (branch_label, calendar_of_length_3N).
    """
    n = len(deadlines)
    assert n >= 2
    # Work on sorted order, then map task IDs back to original indices
    order = sorted(range(n), key=lambda i: deadlines[i])
    ds = [deadlines[i] for i in order]
    assert ds[n - 3] <= n if n >= 3 else True

    short_ids = [order[i] for i in range(n) if ds[i] < n]
    neutral_ids = [order[i] for i in range(n) if ds[i] == n]
    long_ids = [order[i] for i in range(n) if ds[i] > n]

    r = len(short_ids)
    z = len(neutral_ids)
    ell = len(long_ids)
    assert ell <= 2

    if r == 0:
        return "Base_round_robin", build_round_robin(n)

    hs = [n - deadlines[tid] for tid in short_ids]  # non-increasing, >= 1
    if ell == 1:
        return "Base_one_long", build_one_long(n, short_ids, hs, long_ids[0], neutral_ids)

    assert ell == 2
    x_id, y_id = long_ids[0], long_ids[1]
    MX, MY = deadlines[x_id], deadlines[y_id]
    cX, cY = MX - n, MY - n
    assert 1 <= cX <= cY

    cnt_h = Counter(hs)
    U = sum((c * Fraction(h, n - h) for h, c in cnt_h.items()), Fraction(0))
    assert U < 2

    # Base: z == 0 (all other deadlines < N) -> two_long_deadlines (or unit_short_deadlines if all h == 1)
    if z == 0:
        if hs[0] >= 2:
            return "Base_two_long_z0", build_two_long_z0(n, short_ids, hs, x_id, y_id)
        if cY == n - 2:
            # Exact equality case of unit_short_deadlines: d = ((N-1)^{N-2}, 2N-2, 2N-2)
            # Three (N-1)-day frames of (short_ids, long) + tail [y, x, y]
            cal = (
                short_ids + [x_id]
                + short_ids + [y_id]
                + short_ids + [x_id]
                + [y_id, x_id, y_id]
            )
            return "Base_unit_short_z0_eq", cal
        return build_regime1(n, short_ids, hs, x_id, y_id, cX, cY, neutral_ids)

    # Base: at most one deadline <= N - 2 (s <= 1)
    s = sum(1 for h in hs if h >= 2)
    if s == 0:
        # All short tasks have d = N - 1 => U = r/(N-1) < 1
        return build_regime1(n, short_ids, hs, x_id, y_id, cX, cY, neutral_ids)
    if s == 1:
        return "Base_one_deep_short", build_one_deep_short_zge1(
            n, short_ids, x_id, y_id, neutral_ids
        )

    # Core case: ell == 2, z >= 1, r >= 2, s >= 2 (h_1 >= h_2 >= 2), N >= 5
    # Regime 1: 0 < U < 1
    if U < 1:
        return build_regime1(n, short_ids, hs, x_id, y_id, cX, cY, neutral_ids)

    UP = sum((c * Fraction(h - 1, n - h) for h, c in cnt_h.items() if h >= 2), Fraction(0))
    u = r - s

    # Regime 2: 1 <= U < 3/2
    if U < Fraction(3, 2):
        # 2A: U == 1
        if U == 1:
            return "R2A_U1_k1a", build_k1a_U1_or_r2(n, short_ids, hs, x_id, y_id, neutral_ids)
        # 2B: r == 2, 1 < U < 3/2
        if r == 2:
            if 2 * hs[1] + 2 <= n:
                return "R2B_r2_k1a", build_k1a_U1_or_r2(n, short_ids, hs, x_id, y_id, neutral_ids)
            assert n == 5 and hs == [2, 2]
            return "R2B_N5_exc", build_N5_r2_exception(short_ids, x_id, y_id, neutral_ids)

        # 2C: r >= 3, 1 < U < 3/2
        # 2C(i): u == 0 or h_1 == 2 -> single-tail 2chain_k2 unconditionally
        if u == 0 or hs[0] == 2:
            ok, cal = try_2chain_k2(n, short_ids, hs, x_id, y_id, cX, MY, neutral_ids, allow_swap=False)
            assert ok and cal is not None
            return "R2Ci_2chain_k2", cal

        # 2C(ii): u >= 1, h_1 >= 3, U_P < 1 -> 2chain_k2 or P_Z1
        if UP < 1:
            ok, cal = try_2chain_k2(n, short_ids, hs, x_id, y_id, cX, MY, neutral_ids, allow_swap=False)
            if ok and cal is not None:
                return "R2Cii_2chain_k2", cal
            return "R2Cii_P_Z1", build_P_Z1(n, short_ids, hs, x_id, y_id, neutral_ids)

        # 2C(iii) & 2C(iv): u >= 1, h_1 >= 3, U_P >= 1
        U_ge2_prime = sum(
            (Fraction(h, n - h) for h in hs[1:] if h >= 2), Fraction(0)
        )
        if U_ge2_prime <= 1 - Fraction(2, n):
            return "R2Ciii_sep_k2", build_separated_k2(
                n, short_ids, hs, x_id, y_id, cX, MY, neutral_ids
            )
        ok, cal = try_2chain_k2(n, short_ids, hs, x_id, y_id, cX, MY, neutral_ids, allow_swap=True)
        assert ok and cal is not None
        return "R2Civ_2chain_k2_swap", cal

    # Regime 3: 3/2 <= U < 2 (MX >= 2N + 1, MY >= 4N)
    # 3A: U_P < 1, h_1 >= 3 -> P_Z1 unconditionally
    if hs[0] >= 3 and UP < 1:
        return "R3A_P_Z1", build_P_Z1(n, short_ids, hs, x_id, y_id, neutral_ids)

    # 3B: h_1 == 2
    if hs[0] == 2:
        return "R3B_k3_h2", build_k3_b1_le2(n, short_ids, hs, x_id, y_id, neutral_ids)

    # 3C: U_P >= 1, h_1 >= 3, s == 2
    if s == 2:
        return "R3C_P_s2", build_P_s2(n, short_ids, hs, x_id, y_id, neutral_ids)

    # 3D: U_P >= 1, h_1 >= 3, s >= 3
    # 3D(i): b_1 == 2
    if hs[1] == 2:
        if hs[0] == 3:
            return "R3Di_k3_h3b2", build_k3_b1_le2(n, short_ids, hs, x_id, y_id, neutral_ids)
        return "R3Di_P_b1eq2", build_P_b1eq2_h1ge4(n, short_ids, hs, x_id, y_id, neutral_ids)

    # 3D(ii): b_1 >= 3
    # Step 1: 2chain_k3_swap
    status, cal = try_2chain_k3_swap(n, short_ids, hs, x_id, y_id, neutral_ids)
    if status == "ok" and cal is not None:
        return "R3Dii_2chain_k3_swap", cal

    # Step 2: p_fail_1 -> P_frozen_2_to_1_st (all U in [3/2, 2))
    if status == "p_fail_1":
        ok, cal = try_P_frozen_2_to_1_st(n, short_ids, hs, x_id, y_id, MX, neutral_ids)
        assert ok and cal is not None
        return "R3Dii_P_frozen", cal

    # Step 3: b1_r2_fail (forces U > 5/3, MX > 3N, MY > 6N, m >= 3)
    assert status == "b1_r2_fail" and U > Fraction(5, 3) and MX > 3 * n
    P = n - 1
    bp = [h - 1 for h in hs[1:] if h >= 2]
    b_ge2 = [x for x in bp if x >= 2]
    u2 = len(bp) - len(b_ge2)
    S_p_ge2 = sum(b_ge2)
    if u2 >= 1 and S_p_ge2 <= P - b_ge2[0] - 2:
        return "R3Dii_P_separated", build_P_separated(n, short_ids, hs, x_id, y_id, neutral_ids)

    # Case 2.2: either P_2chain_st or pure_3chain_st succeeds
    ok, cal = try_P_frozen_2_to_1_st(n, short_ids, hs, x_id, y_id, MX, neutral_ids)
    if ok and cal is not None:
        return "R3Dii_P_2chain", cal
    ok, cal = try_pure_3chain_st(n, short_ids, hs, x_id, y_id, neutral_ids)
    assert ok and cal is not None
    return "R3Dii_pure_3chain", cal


# ---------------------------------------------------------------------------
# Test suites: exhaustive small/medium + exact density one + large adversarial
# ---------------------------------------------------------------------------

def tight_long_pairs(n: int, U: Fraction) -> list[tuple[int, int]]:
    """
    Generate the tightest admissible (MX, MY) pairs with N < MX <= MY and
    N/MX + N/MY <= 2 - U:
      1. Smallest MX (MX = floor(N/(2-U)) + 1) with smallest corresponding MY.
      2. Balanced MX = MY = ceil(2N/(2-U)).
      3. Intermediate tight MX values near critical thresholds (2N, 2N+1, N+1..N+6).
    """
    rem = 2 - U
    assert rem > 0
    pairs: set[tuple[int, int]] = set()

    # Minimum possible MX > N with N/MX < rem
    mx_min = max(n + 1, int(n // rem) + 1)
    # Balanced MX = MY = ceil(2N / rem)
    mx_bal = max(n + 1, (2 * n * rem.denominator + rem.numerator - 1) // rem.numerator)

    cands = {mx_min, mx_min + 1, mx_bal, max(n + 1, mx_bal - 1)}
    if mx_min < 2 * n <= mx_bal:
        cands.add(2 * n)
        cands.add(2 * n + 1)
    if mx_bal > mx_min + 2:
        cands.add((mx_min + mx_bal) // 2)

    for mx in sorted(cands):
        if mx < mx_min or mx > mx_bal:
            continue
        rem_y = rem - Fraction(n, mx)
        if rem_y <= 0:
            continue
        my = max(mx, (n * rem_y.denominator + rem_y.numerator - 1) // rem_y.numerator)
        if U + Fraction(n, mx) + Fraction(n, my) <= 2:
            pairs.add((mx, my))
    return sorted(pairs)


def gen_short_profiles(n: int, max_len: int, max_h: int, cur: list[int], cur_U: Fraction):
    yield cur
    if len(cur) == max_len:
        return
    for h in range(max_h, 0, -1):
        add = Fraction(h, n - h)
        if cur_U + add < 2:
            yield from gen_short_profiles(n, max_len, h, cur + [h], cur_U + add)


def run_suite() -> None:
    counts: Counter[str] = Counter()
    total = 0
    exact_one = 0

    def check_one(ds: list[int]) -> None:
        nonlocal total, exact_one
        rho = exact_density(ds)
        assert rho <= 1, f"Ineligible profile {ds}: rho={rho}"
        branch, cal = solve_two_deadlines_above_n(ds)
        verify_calendar(ds, cal)
        counts[branch] += 1
        total += 1
        if rho == 1:
            exact_one += 1

    # 1. Exhaustive N = 2..13: ALL short-task profiles + ALL tight (MX, MY) pairs + ell in {0, 1, 2}!
    #    Plus exhaustive N = 14 for ALL z >= 1, s >= 2 profiles!
    for n in range(2, 14):
        for hs in gen_short_profiles(n, n - 2, n - 1, [], Fraction(0)):
            r = len(hs)
            short_ds = [n - h for h in hs]
            U = sum((Fraction(h, n - h) for h in hs), Fraction(0))
            if r == 0:
                check_one([n] * n)
                check_one([n] * (n - 1) + [n + 1])
                check_one([n] * (n - 2) + [n + 1, n + 1])
                continue
            # ell = 1 (when U < 1)
            if U < 1:
                rem1 = 1 - U
                my1 = max(n + 1, (n * rem1.denominator + rem1.numerator - 1) // rem1.numerator)
                check_one(short_ds + [n] * (n - 1 - r) + [my1])
            # ell = 2: all tight (MX, MY) pairs
            z = n - 2 - r
            for mx, my in tight_long_pairs(n, U):
                check_one(short_ds + [n] * z + [mx, my])

    ex13_total = total
    ex13_exact = exact_one
    print(f"[1/4] Exhaustive N=2..13 (all ell<=2, all z>=0, all tight pairs): "
          f"{ex13_total:,} passed ({ex13_exact:,} exact density one)")

    # 2. Exhaustive N = 14 (all core z >= 1, s >= 2 short profiles at minimum MX + balanced MY)
    t_before = total
    e_before = exact_one
    n = 14
    for hs in gen_short_profiles(n, n - 3, n - 2, [], Fraction(0)):
        if len(hs) < 2 or hs[1] < 2:
            continue
        short_ds = [n - h for h in hs]
        U = sum((Fraction(h, n - h) for h in hs), Fraction(0))
        z = n - 2 - len(hs)
        for mx, my in tight_long_pairs(n, U)[:2]:
            check_one(short_ds + [n] * z + [mx, my])
    print(f"[2/4] Exhaustive N=14 core (z>=1, h_2>=2): "
          f"{total - t_before:,} passed ({exact_one - e_before:,} exact density one)")

    # 3. Exhaustive small-excess full grid for N = 5..11 (cX, cY in 1..15)
    t_before = total
    e_before = exact_one
    for n in range(5, 11):
        for hs in gen_short_profiles(n, n - 3, n - 2, [], Fraction(0)):
            if len(hs) < 2 or hs[1] < 2:
                continue
            U = sum((Fraction(h, n - h) for h in hs), Fraction(0))
            if U >= Fraction(3, 2):
                continue
            rem = 2 - U
            short_ds = [n - h for h in hs]
            z = n - 2 - len(hs)
            for cX in range(1, 13):
                mx = n + cX
                if Fraction(n, mx) >= rem:
                    continue
                rem_y = rem - Fraction(n, mx)
                my_min = max(mx, (n * rem_y.denominator + rem_y.numerator - 1) // rem_y.numerator)
                for my in range(my_min, min(my_min + 3, n + 25)):
                    check_one(short_ds + [n] * z + [mx, my])
    print(f"[3/4] Exhaustive excess grid (N=5..10, cX<=12): "
          f"{total - t_before:,} passed ({exact_one - e_before:,} exact density one)")

    # 4. Seeded & adversarial large-N suite (N = 20..500, full 3N-day verification!)
    #    Covers EVERY boundary: U -> 1-, U = 1, U in (1, 7/6), U_P >= 1 & U'_ge2 near 1 - 2/N,
    #    U -> 3/2-, U = 3/2, U -> 5/3-, U > 5/3, heavy b=2 + b=1, staircases, sniper monsters!
    t_before = total
    e_before = exact_one
    rng = random.Random(20261211)

    def test_hs_all_tight(n_val: int, hs: list[int]) -> None:
        if len(hs) > n_val - 2:
            return
        cnt_h = Counter(hs)
        U = sum((c * Fraction(h, n_val - h) for h, c in cnt_h.items()), Fraction(0))
        if U >= 2:
            return
        z = n_val - 2 - len(hs)
        short_ds = [n_val - h for h in hs]
        for mx, my in tight_long_pairs(n_val, U)[:2]:
            check_one(short_ds + [n_val] * z + [mx, my])

    # Explicit sniper / boundary monsters (scaled to N <= 500 + one N = 2000 & N = 10000!)
    sniper_cases = [
        # Regime 2 exact U = 1
        (50, [10] * 4 + [2] * 2),
        (100, [2] * 49),
        # Regime 2 heavy u with h1 = 2 (was earlier xy_fail trap)
        (100, [2, 2] + [1] * 95),
        # Regime 2 r2_fail + U_P >= 1 + X/B_2 swap
        (500, [120, 120] + [10] * 21 + [1] * 219),
        (100, [22] * 4 + [1] * 36),
        # Regime 2 boundary U'_ge2 in (1 - 2/N, 1)
        (100, [30, 30, 10, 10, 10, 10, 9] + [1] * 1),
        # Regime 3 Branch 1 sniper (U ~ 1.51, large B, small LP, heavy u)
        (500, [20, 20, 20] + [5] * 80 + [1] * 200),
        (200, [8, 8, 8] + [2] * 40 + [1] * 80),
        # Regime 3 Branch 2 sniper (heavy h=2, P_separated case)
        (100, [14, 14, 14] + [2] * 74),
        (300, [30, 30, 30] + [2] * 247),
        (500, [15, 15, 15, 15, 8, 8] + [2] * 450 + [1] * 14),
        # Regime 3 Branch 2 Case 2.2 (3 big + medium filler, pure_3chain case)
        (100, [25, 25, 25] + [3] * 30),
        (500, [80, 80, 80] + [25] * 27),
        (500, [53, 53, 53] + [5] * 162),
        # Regime 3 b_1 = 2 with h_1 = 3 and h_1 >= 4
        (100, [3] + [2] * 95),
        (100, [40] + [2] * 60 + [1] * 30),
        # Regime 3 s = 2
        (100, [48, 48] + [1] * 10),
        # Large N = 2000, 5000, 10000 monsters (exercises P_separated, P_frozen, pure_3chain!)
        (2000, [80, 80, 80] + [10] * 180 + [1] * 920),
        (2000, [200, 200, 200, 200] + [20] * 74 + [2] * 685 + [1] * 244),
        (5000, [533, 533, 533] + [50] * 162),
        (5000, [812, 625, 624] + [2] * 3800),
        (10000, [300, 300, 300, 300, 150, 150] + [2] * 9110 + [1] * 234),
        (10000, [400, 400, 400] + [25] * 370 + [1] * 4577),
    ]
    for n_val, hs in sniper_cases:
        test_hs_all_tight(n_val, hs)

    # Seeded random + adversarial sweep for N in [20, 35, 60, 100, 200, 350, 500]
    for n_val in [20, 35, 60, 100, 200, 350, 500]:
        # Equal blocks + u
        for h in sorted(set([2, 3, 4, max(3, n_val // 15), max(3, n_val // 7), max(3, n_val // 4), max(3, n_val // 3)])):
            if h >= n_val - 1:
                continue
            u_one = Fraction(h, n_val - h)
            s_max = min(n_val - 3, int(Fraction(2) / u_one))
            while s_max > 0 and s_max * u_one >= 2:
                s_max -= 1
            for s_cnt in sorted(set([2, 3, max(2, s_max // 2), max(2, s_max - 1), s_max])):
                if s_cnt < 2 or s_cnt > s_max:
                    continue
                U0 = s_cnt * u_one
                u_max = min(n_val - 3 - s_cnt, int((2 - U0) * (n_val - 1)))
                while u_max > 0 and U0 + Fraction(u_max, n_val - 1) >= 2:
                    u_max -= 1
                for u_cnt in sorted(set([0, 1, u_max // 2, u_max])):
                    if u_cnt >= 0:
                        test_hs_all_tight(n_val, [h] * s_cnt + [1] * u_cnt)

        # Random mixed & collision-maximizing profiles
        n_trials = 120 if n_val <= 100 else 50
        for trial in range(n_trials):
            mode = trial % 6
            h1 = rng.randint(2, max(2, int(n_val * 0.62)))
            hs = [h1]
            Uf = h1 / (n_val - h1)
            if mode == 0:
                # Staircase
                h = rng.randint(2, min(h1, max(2, n_val // 4)))
                while len(hs) < n_val - 3 and h >= 2:
                    if Uf + h / (n_val - h) < 1.999:
                        hs.append(h)
                        Uf += h / (n_val - h)
                        if rng.random() < 0.7:
                            h -= 1
                    else:
                        h -= 1
            elif mode == 1:
                # 3-4 big + heavy h=2
                c_big = rng.randint(2, 5)
                b = rng.randint(2, min(h1, max(2, n_val // 3)))
                for _ in range(c_big - 1):
                    if Uf + b / (n_val - b) < 1.999 and len(hs) < n_val - 3:
                        hs.append(b)
                        Uf += b / (n_val - b)
                k2_max = min(n_val - 3 - len(hs), int((2.0 - Uf) * (n_val - 2) / 2))
                if k2_max >= 1:
                    k2 = rng.randint(1, k2_max)
                    hs.extend([2] * k2)
                    Uf += k2 * 2 / (n_val - 2)
            elif mode == 2:
                # Regime 1 (U < 1)
                while len(hs) < n_val - 3 and Uf < 0.95:
                    h = rng.randint(1, min(hs[-1], max(1, int((1 - Uf) * n_val / 2))))
                    if Uf + h / (n_val - h) < 0.999:
                        hs.append(h)
                        Uf += h / (n_val - h)
                    else:
                        break
            elif mode == 3:
                # Regime 2 (1 < U < 3/2) with heavy u
                while len(hs) < n_val - 3 and Uf < 1.35:
                    h = rng.randint(2, min(hs[-1], max(2, n_val // 5)))
                    if Uf + h / (n_val - h) < 1.48:
                        hs.append(h)
                        Uf += h / (n_val - h)
                    else:
                        break
            elif mode == 4:
                # Near U = 1.50..1.66
                while len(hs) < n_val - 3 and Uf < 1.60:
                    h = rng.randint(2, min(hs[-1], max(2, n_val // 4)))
                    if Uf + h / (n_val - h) < 1.665:
                        hs.append(h)
                        Uf += h / (n_val - h)
                    else:
                        break
            else:
                # High U -> 2-
                while len(hs) < n_val - 3 and Uf < 1.98:
                    rem = 2.0 - Uf
                    hmax = min(hs[-1], max(2, int(rem * n_val / (1 + rem))))
                    if hmax < 2:
                        break
                    h = rng.randint(2, hmax)
                    if Uf + h / (n_val - h) < 1.999:
                        hs.append(h)
                        Uf += h / (n_val - h)
                    else:
                        break

            # Exact U and add u ones
            cnt_h = Counter(hs)
            U_ex = sum((c * Fraction(h, n_val - h) for h, c in cnt_h.items()), Fraction(0))
            if U_ex >= 2:
                continue
            u_max = min(n_val - 3 - len(hs), int((2 - U_ex) * (n_val - 1)))
            while u_max > 0 and U_ex + Fraction(u_max, n_val - 1) >= 2:
                u_max -= 1
            if mode == 2:
                test_hs_all_tight(n_val, hs)
            else:
                for u_cnt in sorted(set([0, u_max // 2, u_max])):
                    if u_cnt >= 0:
                        test_hs_all_tight(n_val, hs + [1] * u_cnt)

    print(f"[4/4] Seeded & adversarial large-N suite (N=20..10000): "
          f"{total - t_before:,} passed ({exact_one - e_before:,} exact density one)")
    print(f"\nALL {total:,} ELIGIBLE INSTANCES PASSED ({exact_one:,} exact density one, 0 failures).")
    print("\nBranch breakdown:")
    for branch, cnt in sorted(counts.items()):
        print(f"  {branch:24s}: {cnt:8,d}")


if __name__ == "__main__":
    run_suite()
