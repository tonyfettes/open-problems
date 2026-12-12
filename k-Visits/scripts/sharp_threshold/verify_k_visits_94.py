#!/usr/bin/env python3
"""Exact checks for the k >= 94 extension in notes/sharp_threshold/k_visits_94.md."""

from fractions import Fraction as Q
from math import ceil

from verify_k_visits_theta import (
    check_core_template,
    max_ratio_over_all_d,
    w_single,
)

E = Q(1, 188)
P1 = Q(5, 6)
P2 = Q(17, 20)
RHO = P1 + E


def density(deadlines):
    return sum((Q(1, d) for d in deadlines), Q(0))


def slots(word, deadlines):
    assert set(word) - {"*"} == {chr(65 + i) for i in range(len(deadlines))}
    specs = [
        (d, [j + 1 for j, c in enumerate(word) if c == chr(65 + i)])
        for i, d in enumerate(deadlines)
    ]
    return check_core_template(len(word), specs)


def bound(period, free, budget, *, minimum=1, exclude=()):
    assert budget > 0
    first = max(minimum, ceil(1 / budget))
    ratio, _ = max_ratio_over_all_d(period, free, first, set(exclude))
    assert isinstance(ratio, Q)
    return budget * ratio


def template_bound(word, deadlines):
    return bound(len(word), slots(word, deadlines), RHO - density(deadlines))


def check_cases():
    # 1, 2b, 3a.
    assert RHO == Q(473, 564) <= P2
    r = RHO - Q(1, 2)
    assert r < Q(2, 5) and r < density((4, 5))
    assert w_single(2, [2], 5) == 2
    assert max(
        bound(2, [2], r, minimum=4, exclude=(5,)),
        Q(1, 2) + bound(2, [2], r - Q(1, 5), minimum=6),
    ) <= Q(6967, 8460) < P1
    assert bound(3, [3], RHO - density((3, 3))) <= Q(97, 141) < P1

    # 3c: include the newly allowed 19 as a template task.
    r = RHO - density((3, 4, 5))
    assert r < Q(1, 18) and r < Q(2, 19)
    assert max(
        bound(10, [3], r, exclude=(19,)),
        template_bound("*BACABDACBABCA", (3, 4, 5, 19)),
    ) <= Q(377, 470) < P1

    # 3d: up to two 10s; distinguish up to two 13s after one 10.
    free = [3, 5, 8]
    r = RHO - density((3, 4))
    assert r < Q(3, 10) and r - Q(1, 10) < Q(3, 13)
    assert w_single(8, free, 10) == 3 and w_single(8, free, 13) == 4
    assert max(
        bound(8, free, r, minimum=6, exclude=(7, 10)),
        Q(2, 3) + bound(8, free, r - Q(2, 10)),
        *(
            Q(1, 3) + Q(m, 4)
            + bound(8, free, r - Q(1, 10) - Q(m, 13), minimum=6, exclude=(7, 10, 13))
            for m in (0, 1)
        ),
        template_bound("*ABCAEBADABEACBADAB", (3, 4, 10, 13, 13)),
    ) <= Q(587, 705) < P1

    # 3e: a 9 is handled by the finite argument; otherwise use period 16.
    r = RHO - density((3, 4, 7))
    assert r < Q(1, 8) and r < Q(2, 10)
    assert r - Q(1, 9) < Q(1, 9)  # A feasible 9 is next after the 7.
    free = [5, 11, 16]
    assert check_core_template(16, [
        (3, [1, 4, 7, 9, 12, 15]), (4, [2, 6, 10, 14]),
        (7, [3, 8, 13]), (10, [5, 11]),
    ]) == [16]
    assert r < Q(2, 15) and w_single(16, free, 15) == 2
    assert max(
        bound(16, [16], r - Q(1, 10)),
        *(
            Q(m, 2) + bound(16, free, r - Q(m, 15), minimum=11, exclude=(15,))
            for m in (0, 1)
        ),
    ) <= Q(1157, 1410) < P1

    # 3f: all reduced deadlines are >= 4; separate the exceptional 7 and 10s.
    r = RHO - Q(1, 3)
    free = [2, 3]
    assert w_single(3, free, 6) == 4
    assert w_single(3, free, 7) == 4 and w_single(3, free, 10) == 6
    assert r - Q(1, 7) < Q(4, 10)
    assert max(
        bound(3, free, r, minimum=6, exclude=(7,)),
        *(
            Q(1, 4) + Q(m, 6)
            + bound(3, free, r - Q(1, 7) - Q(m, 10), minimum=6, exclude=(7, 10))
            for m in range(4)
        ),
    ) <= Q(22343, 26320) < P2

    # 3g: a single 8, then a possible single 11.
    r = RHO - density((3, 7, 7))
    free = [3, 6, 8, 11, 14]
    assert r < Q(2, 8) and r - Q(1, 8) < min(Q(1, 10), Q(2, 11))
    assert w_single(14, free, 8) == 2
    assert max(
        bound(14, free, r, minimum=6, exclude=(8,)),
        Q(1, 2) + bound(14, free, r - Q(1, 8), minimum=12),
        template_bound("*CADABEACEADBA", (3, 7, 7, 8, 11)),
    ) <= Q(8501, 10528) < P1

    # 3h: a multiple of three gives slack, or separate up to three 11s.
    free = [3, 5, 8, 9, 12, 14]
    r = RHO - density((3, 5))
    assert r < Q(4, 11) and w_single(14, free, 11) == 4
    assert max_ratio_over_all_d(3, [2, 3], 5, {7})[0] == Q(5, 3)
    assert max(
        Q(5, 3) * (RHO - Q(1, 3)) - Q(1, 72),
        *(
            Q(m, 4) + bound(14, free, r - Q(m, 11), minimum=5, exclude=(6, 7, 9, 11, 12))
            for m in range(4)
        ),
    ) <= Q(3439, 4136) < P1

    # 3i: use the 28-day parent template except for two new cyclic words.
    assert min(density((3, 5, 5, 7)), density((3, 5, 6, 7))) > RHO
    core = [(3, [1, 4, 7, 9, 12, 15, 18, 21, 23, 26]),
            (5, [2, 6, 11, 14, 19, 22, 27]), (7, [3, 10, 17, 24])]
    free = check_core_template(28, core)
    after_8 = check_core_template(28, core + [(8, [5, 13, 20, 28])])
    after_11 = check_core_template(28, core + [(11, [5, 16, 25])])
    after_13 = check_core_template(28, core + [(11, [5, 16, 25]), (13, [8, 20, 28])])
    r = RHO - density((3, 5, 7))
    r12 = r - Q(1, 12)  # Upper bound also for d4 = 11.
    assert r12 < min(Q(2, 15), Q(2, 22))
    assert r < Q(3, 16)
    assert all(w_single(28, free, d) == 2 for d in (9, 10))
    assert w_single(28, after_11, 22) == 2 and w_single(28, free, 16) == 3
    assert max(
        template_bound("*ABDABCADBAC", (3, 5, 7, 7)),
        bound(28, after_8, r - Q(1, 8)),
        Q(1, 2) + bound(28, free, r - Q(1, 10)),
        bound(28, after_13, r12 - Q(1, 15)),
        bound(28, after_11, r12, minimum=16, exclude=(22,)),
        Q(1, 2) + bound(28, after_11, r12 - Q(1, 22), minimum=16),
        *(Q(m, 3) + bound(28, free, r - Q(m, 16), minimum=13, exclude=(16,))
          for m in (0, 1)),
        template_bound("*ABCABEACBAD", (3, 5, 7, 16, 16)),
    ) <= Q(13157, 15792) < P1


def check_third_prefix():
    deadlines = (3, 4, 7, 9)
    assert not slots("ABDABC", deadlines)
    assert density(deadlines) == P1 + Q(1, 252)

    def b(k):
        return 2 * k - k % 2

    assert b(93) == 185 < 188 == b(94)
    assert b(125) == 249 < 252 == b(126)
    r = Q(1, b(94)) - Q(1, 252)
    assert r == Q(4, 2961) and 504 * r < 1
    assert r / (1 - 504 * r) <= Q(4, 945) < P1

    # Reachable age graph. Visiting another task projects to an idle step.
    start = (0,) * len(deadlines)
    pending = [start]
    graph = {start: []}
    idle = []
    for state in pending:
        for visit in range(-1, len(deadlines)):
            nxt = tuple(0 if j == visit else age + 1 for j, age in enumerate(state))
            if any(age >= d for age, d in zip(nxt, deadlines)):
                continue
            if nxt not in graph:
                graph[nxt] = []
                pending.append(nxt)
            graph[state].append(nxt)
            if visit == -1:
                idle.append((state, nxt))

    for source, target in idle:
        queue = [target]
        seen = {target}
        for state in queue:
            assert state != source, "an idle edge lies on a reachable cycle"
            for nxt in graph[state]:
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append(nxt)
    print(f"Third prefix: {len(graph)} reachable states, {len(idle)} idle edges, no idle cycle")


if __name__ == "__main__":
    check_cases()
    check_third_prefix()
    print("k >= 94: exact density and template checks passed")
