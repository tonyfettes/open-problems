#!/usr/bin/env python3
"""Construct nonintersecting vacancy paths and audit the resulting mixed calendars."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, permutations
from random import Random

from check_extra_horizon import available
from check_mixed_horizon import density
from check_second_visit_exchange import audit, core, restore
from check_slack_chains import capacity


def split_two(d, slacks):
    """The subset-sum test, returning two paths which may initially intersect."""
    assert d > 0 and len(slacks) >= d
    caps = sorted((min(v, d + 1) for v in slacks), reverse=True)[:d]
    total = sum(caps)
    if total < 2 * d:
        return None
    # A minimal subset crossing d-1 has sum at most 2d-1 (empty for d=1).
    pred = {0: None}
    for i, v in enumerate(caps):
        for u in list(pred):
            if u < d - 1:
                pred.setdefault(u + v, (u, i))
    goal = next((u for u in pred if d - 1 <= u <= total - d + 1), None)
    if goal is None:
        return None
    left = set()
    u = goal
    while u:
        u, i = pred[u]
        left.add(i)
    if goal < d:
        left = set(range(d)) - left
        goal = total - goal
    cross = int(goal > d and total - goal < d)
    paths = [[0], [1]]
    ends = (d + cross, d + 1 - cross)
    for i, v in enumerate(caps):
        side = int(i not in left)
        path = paths[side]
        if path[-1] < ends[side] and v:
            path.append(min(path[-1] + v, ends[side]))
    assert paths[0][-1] == ends[0] and paths[1][-1] == ends[1]
    return paths


def lengths(path):
    return [v - u for u, v in zip(path, path[1:])]


def orient(paths, t, before, after):
    """Put the chosen incoming and outgoing edges on the first path at t."""
    a, b = paths[before], paths[1 - before]
    if before == after:
        return a, b
    i, j = a.index(t), b.index(t)
    return a[:i] + b[j:], b[:j] + a[i:]


def uncross(d, paths, events):
    """Remove intersections, preserving all jump lengths, including multiplicity."""
    while common := set(paths[0]).intersection(paths[1]):
        t = max(common)
        if t < d:
            # At the rightmost intersection the two successors are distinct.
            pos = [p.index(t) for p in paths]
            jump, src = min((t - p[j - 1], i)
                            for i, (p, j) in enumerate(zip(paths, pos)) if j)
            dst = next(i for i, (p, j) in enumerate(zip(paths, pos))
                       if p[j + 1] - t != jump)
            a, b = orient(paths, t, src, dst)
            j = a.index(t)
            a[j] = a[j - 1] + a[j + 1] - t
            assert a[j] > t or a[j] not in b
            events["forward" if a[j] > t else "direct"] += 1
            paths = [a, b]
            continue
        # The last collision is at d. Chase a collision with a unit exit left.
        assert t == d
        hole = max(set(range(d)) - set(paths[0]) - set(paths[1]))
        while True:
            assert hole < t
            pos = [p.index(t) for p in paths]
            src = next((i for i in range(2) if paths[i][pos[i] - 1] < t - 1), None)
            if src is None:
                events["back through ones"] += 1
                t -= 1
                continue
            dst = next(i for i in range(2) if paths[i][pos[i] + 1 : pos[i] + 2] == [t + 1])
            a, b = orient(paths, t, src, dst)
            j = a.index(t)
            x = a[j - 1] + 1
            if x not in b:
                a[j] = x
                paths = [a, b]
                events["fill gap"] += 1
                break
            lo, hi = b.index(x), b.index(t)
            jumps = lengths(b[lo : hi + 1])
            if max(jumps) > 1:
                u = a[:j]
                for v in sorted(jumps + [1], reverse=True):
                    u.append(u[-1] + v)
                assert u[-1] == t
                paths = [u + b[hi + 1 :], b[:lo + 1] + a[j + 1 :]]
                events["reorder"] += 1
                break
            a[j] = x
            paths = [a, b]
            t = x
            events["back to first"] += 1
    return paths


def two(d, slacks, events):
    if d == 0:
        return [[0], [1]]
    paths = split_two(d, slacks)
    if paths is None:
        return None
    before = sorted(lengths(paths[0]) + lengths(paths[1]))
    paths = uncross(d, paths, events)
    assert sorted(lengths(paths[0]) + lengths(paths[1])) == before
    return paths


def frontier(k, d, slacks):
    """Exact small-instance search. Keep k distinct tips and residual capacities."""
    bound = d + k - 1
    caps = tuple(sorted((min(v, bound) for v in slacks if v), reverse=True)[:d])
    target = tuple(range(d, d + k))

    @cache
    def solve(tips, unused):
        if tips == target:
            return ()
        if sum(tips) + sum(unused) < sum(target) or not unused:
            return None
        x = tips[0]
        for y in range(min(bound, x + unused[0]), x, -1):
            if y in tips:
                continue
            i = max(i for i, v in enumerate(unused) if v >= y - x)
            tail = solve(tuple(sorted(tips[1:] + (y,))), unused[:i] + unused[i + 1 :])
            if tail is not None:
                return ((x, y),) + tail
        return None

    edges = solve(tuple(range(k)), caps)
    if edges is None:
        return None
    paths = {i: [i] for i in range(k)}
    for x, y in edges:
        paths[y] = paths.pop(x) + [y]
    return sorted(paths.values())


def verify(k, d, s, paths):
    assert sorted(p[0] for p in paths) == list(range(k))
    assert sorted(p[-1] for p in paths) == list(range(d, d + k))
    vertices = [x for p in paths for x in p]
    assert len(set(vertices)) == len(vertices)
    jumps = sorted((v for p in paths for v in lengths(p)), reverse=True)
    assert all(x > 0 for x in jumps) and len(jumps) <= d
    assert all(x <= y for x, y in zip(jumps, sorted(s, reverse=True)))


def exhaustive(limit, events):
    stats = Counter()
    for k in range(1, 5):
        for d in range(1, limit + 1):
            jumps = set()
            for perm in permutations(range(k, k + d)):
                js = tuple(sorted(x - i for i, x in enumerate(perm)))
                if js[0] >= 0:
                    jumps.add(js)
            for s in combinations_with_replacement(range(8), d):
                possible = any(all(x <= y for x, y in zip(js, s)) for js in jumps)
                paths = frontier(k, d, s)
                assert (paths is not None) == possible, (k, d, s)
                if possible:
                    verify(k, d, s, paths)
                stats["general"] += 1
                if k == 2:
                    stats["two"] += 1
                    paths = two(d, s, events)
                    assert (paths is not None) == possible, (d, s)
                    if possible:
                        stats["feasible"] += 1
                        stats["additional"] += int(capacity(s, k) < d)
                        verify(k, d, s, paths)
    assert frontier(3, 6, [1] * 3 + [5] * 3) is None
    print("Compared with permutations", dict(stats))


def stress(trials, events):
    rng = Random(811)
    tested = 0
    for _ in range(trials):
        d = rng.randrange(2, 101)
        cross = rng.randrange(2)
        a = rng.randrange(1, d)
        b = d - a
        cuts = []
        for start, end, n in ((0, d + cross, a), (1, d + 1 - cross, b)):
            cuts.append([start] + sorted(rng.sample(range(start + 1, end), n - 1)) + [end])
        s = lengths(cuts[0]) + lengths(cuts[1])
        paths = uncross(d, cuts, events)
        verify(2, d, s, paths)
        assert sorted(lengths(paths[0]) + lengths(paths[1])) == sorted(s)
        verify(2, d, s, two(d, s, events))
        tested += 1
    print("Random path pairs", tested)


def mixed(w, e, slacks, b, singles, events):
    """Two special vacancies, using either both later rows or the path theorem."""
    p = w - len(slacks)
    assert p >= 1 and (not b or p >= 4) and b <= 3
    assert slacks == sorted(slacks) and len(singles) == 3 * p + e - 2 * b
    t = 3 * w + e
    y = min(w, singles[-1] - 2 * w, singles[-2] - 2 * w + 1)
    d = w - y
    assert y >= p + e
    ordinary = slacks[:-e]
    # Each changed entry stores the second and third offsets of that column.
    changes = {}
    if sum(v > 0 for v in ordinary) >= d:
        for x in range(w - 1 - d, w - 1):
            changes[x] = x + 1, x + 2
        name = "both rows"
    else:
        paths = two(d, ordinary, events)
        assert paths is not None
        verify(2, d, ordinary, paths)
        for path in paths:
            for u, v in zip(path, path[1:]):
                x = y - 1 + u
                changes[x] = x, y - 1 + v
        name = "third row"
    # The demand of a column is the larger of its two extra waits.
    triples = []
    for x in range(p + e - 1, w - 1):
        m, z = changes.get(x, (x, x))
        triples.append((x, w + m, 2 * w + z))
    triples.sort(key=lambda row: max(row[1] - row[0], row[2] - row[1]))
    triples += [(w + j - 2, 2 * w + j - 1, 3 * w + j) for j in range(1, e + 1)]
    pairs = [(2 * i - 1, 2 * i) for i in range(1, b + 1)]
    rows = triples + pairs + available(pairs, triples, t)
    assert rows[-2:] == [(2 * w + y - 1,), (2 * w + y,)]
    check_ds = [w + v for v in slacks] + [(t + i) // 2 for i in range(1, b + 1)] + singles
    audit(rows, check_ds, [3] * len(slacks) + [2] * b + [1] * len(singles))
    return name, rows


def calendars(limit, events):
    stats = Counter()
    for w in range(24, limit + 1):
        for e in range(4, min(10, w // 3) + 1):
            for p in (1, 2, 3, 4, 5, 8):
                if p + e + 2 >= w:
                    continue
                for b in range(4 if p >= 4 else 1):
                    c, t = 3 * p + e - 2 * b, 3 * w + e
                    singles = [(2 * (t + i) + 1) // 3 for i in range(1, c + 1)]
                    d = 3 * w - singles[-1]
                    n = w - p - e
                    if not 3 <= d < n:
                        continue
                    for low in ([1] * d, [3] * ((2 * d + 2) // 3 + 1)):
                        if len(low) > d or max(low) > e - 2:
                            continue
                        s = [0] * (n - len(low)) + low + [e - 2] * e
                        name, _ = mixed(w, e, s, b, singles, events)
                        stats[name] += 1
    print("Tight mixed calendars", sum(stats.values()), dict(stats))


def replay(events):
    examples = [
        (208, 4, 0, [0] * 24 + [1] * 30 + [2] * 150, 600, "both rows"),
        (208, 4, 0, [0] * 24 + [1] * 10 + [2] * 173, 595, "both rows"),
        (364, 7, 3, [0] * 90 + [4] * 40 + [5] * 230, 800, "third row"),
    ]
    for w, e, b, s, last, expected in examples:
        p = w - len(s)
        c, t = 3 * p + e - 2 * b, 3 * w + e
        ds = [w + v for v in s] + [(2 * t - 2) // 3] * b + [last] * c
        assert w >= max(52 * e, e * e) and density(ds) <= 1
        assert all(v >= i for i, v in enumerate(s[2 - e :], 1)) and max(s) == e - 2
        counts, tail = core(ds)
        assert counts == [3] * len(s) + [2] * b + [1] * c
        name, rows = mixed(w, e, s, b, [last] * c, events)
        assert name == expected
        restore(ds, rows, tail, Counter())
    print("Full restorations", len(examples))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=6)
    parser.add_argument("--width", type=int, default=64)
    parser.add_argument("--trials", type=int, default=5000)
    args = parser.parse_args()
    if not __debug__ or args.size < 1 or args.width < 24 or args.trials < 0:
        parser.error("enable assertions and use size >= 1, width >= 24 and trials >= 0")
    events = Counter()
    exhaustive(args.size, events)
    stress(args.trials, events)
    calendars(args.width, events)
    replay(events)
    print("Uncrossing steps", dict(events))
