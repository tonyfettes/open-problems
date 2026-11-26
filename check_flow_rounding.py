"""Check the prefix flow, calendar cuts, and schedules in flow_rounding.md."""
from bisect import bisect_left, bisect_right
from collections import deque
from fractions import Fraction
from itertools import accumulate, combinations, permutations, product
from math import ceil, floor

from cycle_rounding import alternating_cycles, min_assignment, quota_matching
from two_visits import canonical_days, valid


def unit_segments(periods, counts, shares):
    deadlines, neighbors = [], []
    for j, (d, m) in enumerate(zip(periods, counts)):
        bins = [[] for _ in range(m)]
        prefix = 0
        for i, row in enumerate(shares):
            if row[j] > 0:
                after = prefix+row[j]
                for k in range(floor(prefix), ceil(after)):
                    bins[k].append(i)
                prefix = after
        assert prefix == m
        deadlines.extend([d]*m)
        neighbors.extend(bins)
    return deadlines, neighbors


def unit_flow(neighbors):
    """Augment unit paths from unmatched segments to unused rows."""
    n = len(neighbors)
    matched, owner = [-1]*n, [-1]*n
    for start in range(n):
        queue = deque([start])
        parent = [-1]*n
        free = -1
        while queue and free < 0:
            token = queue.popleft()
            for row in neighbors[token]:
                if parent[row] >= 0:
                    continue
                parent[row] = token
                if owner[row] < 0:
                    free = row
                    break
                queue.append(owner[row])
        assert free >= 0, "the supplied shares must give a fractional full flow"
        while free >= 0:
            token = parent[free]
            old = matched[token]
            matched[token] = free
            owner[free] = token
            free = old
    return matched


def solve_two_sat(n, clauses):
    """Literal 2*i+v means that variable i takes value v."""
    graph, reverse = [[] for _ in range(2*n)], [[] for _ in range(2*n)]
    for a, b in clauses:
        for u, v in ((a^1, b), (b^1, a)):
            graph[u].append(v)
            reverse[v].append(u)
    seen, order = set(), []
    for root in range(2*n):
        stack = [(root, False)]
        while stack:
            u, leave = stack.pop()
            if leave:
                order.append(u)
            elif u not in seen:
                seen.add(u)
                stack.append((u, True))
                stack.extend((v, False) for v in graph[u] if v not in seen)
    component = [-1]*(2*n)
    for index, root in enumerate(reversed(order)):
        if component[root] >= 0:
            continue
        stack = [root]
        component[root] = index
        while stack:
            for v in reverse[stack.pop()]:
                if component[v] < 0:
                    component[v] = index
                    stack.append(v)
    if any(component[2*i] == component[2*i+1] for i in range(n)):
        return None
    return [component[2*i+1] > component[2*i] for i in range(n)]


def orient_half_cycles(rows, slots, deadlines, neighbors, left):
    """Decide the supported matchings when each unsafe cut depends on at most two cycles."""
    if any(len(options) not in (1, 2) for options in neighbors):
        raise ValueError("expected a half-integral segment graph")
    right = [next((r for r in options if r != l), l) for options, l in zip(neighbors, left)]
    assert sorted(right) == sorted(left)
    cycles = list(alternating_cycles([(r, 0) for r in left], [(r, 0) for r in right]))
    left_cutoff = [rows[r]+d for r, d in zip(left, deadlines)]
    right_cutoff = [rows[r]+d for r, d in zip(right, deadlines)]
    clauses = []
    for capacity, t in enumerate(slots):
        due = sum(u < t for u in left_cutoff)
        changes = []
        for i, cycle in enumerate(cycles):
            delta = sum((right_cutoff[k] < t)-(left_cutoff[k] < t) for k in cycle)
            if delta:
                changes.append((i, delta))
        if due+sum(max(0, delta) for _, delta in changes) <= capacity:
            continue
        if len(changes) > 2:
            raise ValueError("a calendar cut depends on more than two cycles")
        for values in product((0, 1), repeat=len(changes)):
            if due+sum(delta*v for (_, delta), v in zip(changes, values)) > capacity:
                forbidden = [2*i+(1-v) for (i, _), v in zip(changes, values)]
                if not forbidden:
                    return None
                clauses.append((forbidden[0], forbidden[-1]))
    use_right = solve_two_sat(len(cycles), clauses)
    if use_right is None:
        return None
    result = left.copy()
    for cycle, flip in zip(cycles, use_right):
        if flip:
            for k in cycle:
                result[k] = right[k]
    return result


def check_flow(rows, slots, periods, counts, shares, expected_days, expected_size):
    n = len(rows)
    for p, row in zip(rows, shares):
        assert sum(row) == 1 and all(v >= 0 for v in row)
        assert all(v == 0 or p <= d for d, v in zip(periods, row))
    prefix = [[0, *accumulate(row[j] for row in shares)] for j in range(len(periods))]
    risks = {}
    for capacity, t in enumerate(slots):
        s = t-1
        amounts = [xs[bisect_right(rows, s-d)] for xs, d in zip(prefix, periods)]
        assert sum(amounts) <= capacity
        excess = sum(map(ceil, amounts))-capacity
        if excess > 0:
            risks[s] = excess
    assert list(risks) == expected_days
    deadlines, neighbors = unit_segments(periods, counts, shares)
    matched = unit_flow(neighbors)
    if all((2*v).denominator == 1 for row in shares for v in row):
        oriented = orient_half_cycles(rows, slots, deadlines, neighbors, matched)
        assert (oriented is not None) == (expected_size == n)
        if oriented is not None:
            limits = sorted(rows[i]+d for i, d in zip(oriented, deadlines))
            assert all(t <= u for t, u in zip(slots, limits))
    if len(risks) == 1:
        day, = risks
        costs = [[n+1]*n for _ in rows]
        for token, candidates in enumerate(neighbors):
            for i in candidates:
                costs[token][i] = int(rows[i]+deadlines[token] <= day)
        matched = min_assignment(costs)
        assert sum(costs[k][i] for k, i in enumerate(matched)) <= bisect_right(slots, day)

    labels = {i: deadlines[k] for k, i in enumerate(matched)}
    for d, xs in zip(periods, prefix):
        realized = accumulate(labels[i] == d for i in range(n))
        assert all(floor(v) <= k <= ceil(v) for v, k in zip(xs[1:], realized))

    pairs = []
    for i in sorted(labels, key=lambda i: rows[i]+labels[i]):
        t = slots[len(pairs)]
        if t <= rows[i]+labels[i]:
            pairs.append((rows[i], t, labels[i]))
    assert len(pairs) == expected_size
    assert len(pairs) >= n-max(risks.values(), default=0)
    events = sorted((day, k) for k, (p, t, _) in enumerate(pairs) for day in (p, t))
    assert valid([d for _, _, d in pairs], [k for _, k in events])
    return risks


def ring_shares(rows, slots, periods, ring_rows, left, exterior):
    right = left[-1:]+left[:-1]
    matchings = [exterior | dict(zip(ring_rows, cols)) for cols in (left, right)]
    assert all(sorted(m) == rows and sorted(m.values()) == slots for m in matchings)
    shares = [[Fraction(0)]*len(periods) for _ in rows]
    for i, p in enumerate(rows):
        for m in matchings:
            j = bisect_left(periods, max(p, m[p]-p))
            shares[i][j] += Fraction(1, 2)
    return shares


def fixed_row_remainder(rows, slots, periods, shares):
    remaining = slots.copy()
    cutoffs = sorted(p+periods[row.index(1)] for p, row in zip(rows, shares) if 1 in row)
    for cutoff in cutoffs:
        i = bisect_right(remaining, cutoff)-1
        assert i >= 0
        remaining.pop(i)
    return remaining


def check_four_deadlines():
    d, m = (34, 36, 40, 42), (17, 3, 10, 7)
    rows, slots = canonical_days([v for v, k in zip(d, m) for _ in range(k)])
    ring = (7, 9, 15, 21, 27, 25, 19, 13)
    left = (43, 51, 57, 63, 67, 59, 53, 47)
    exterior = dict(zip(sorted(set(rows)-set(ring)), sorted(set(slots)-set(left))))
    for p, q in ((6, 16), (8, 20), (10, 23), (11, 22), (12, 24), (17, 28), (35, 40)):
        exterior[p], exterior[q] = exterior[q], exterior[p]
    y = ring_shares(rows, slots, d, ring, left, exterior)
    check_flow(rows, slots, d, m, y, [], 37)
    assert fixed_row_remainder(rows, slots, d, y) == [1, 2, 3, 4, 5, 43, 44, 45]
    print("37/37 tasks paired, every calendar cut is safe")


def check_global_calendar_cuts(ring, deadlines, slots, fixed, ring_slots):
    """Relabel the eight ring rows freely, retaining all exterior row labels."""
    fixed = sorted(fixed)
    core = frozenset(t-1 for t in ring_slots)
    capacity = {s: bisect_right(slots, s)-bisect_right(fixed, s) for s in range(slots[-1]+1)}
    assert [capacity[s] for s in sorted(core)] == list(range(len(ring)))
    assert all(p <= d for p in ring for d in deadlines)
    labels = set(permutations(deadlines))
    assert len(labels) == 2520

    unique_failures = set()
    pair_passes = 0
    for choice in labels:
        due = sorted(p+d for p, d in zip(ring, choice))
        # Check every day, so a singleton really satisfies all the other cuts.
        failed = {s for s, c in capacity.items() if bisect_right(due, s) > c}
        assert failed & core
        if len(failed) == 1:
            unique_failures.update(failed)
        if failed.isdisjoint((103, 107)):
            pair_passes += 1
    assert unique_failures == core and pair_passes == 1728

    copies = sorted(deadlines, reverse=True)
    active_days = [s for s, c in capacity.items() if 0 <= c < len(ring)
                   and any(p+d <= s for p in ring for d in copies)]
    for early, late in combinations(active_days, 2):
        grades = [[int(p+d <= late)+int(p+d <= early) for d in copies] for p in ring]
        quota = (len(ring)-capacity[late], len(ring)-capacity[early])
        matching = quota_matching(grades, quota)
        assert matching is not None
        due = sorted(p+copies[j] for p, (j, _) in zip(ring, matching))
        assert all(bisect_right(due, s) <= capacity[s] for s in (early, late))
    print("1,728/2,520 ring labelings pass days 103 and 107; the minimum conflict has eight dates")


def calendar_slack(slots, labels):
    cutoff = sorted(p+d for p, d in labels.items())
    return [bisect_right(slots, s)-bisect_right(cutoff, s) for s in range(2*len(labels)+1)]


def verify_labeled_schedule(slots, labels):
    ordered = sorted(labels, key=lambda p: p+labels[p])
    word = [-1]*(2*len(ordered))
    for job, (p, t) in enumerate(zip(ordered, slots)):
        assert p <= labels[p] and t <= p+labels[p]
        word[p-1] = word[t-1] = job
    assert valid([labels[p] for p in ordered], word)


def check_five_deadlines():
    d, m = (68, 69, 71, 72, 85), (10, 2, 2, 2, 65)
    rows, slots = canonical_days([v for v, k in zip(d, m) for _ in range(k)])
    ring = (34, 35, 38, 41, 44, 43, 40, 37)
    left = (103, 107, 110, 113, 115, 111, 108, 105)
    early = sorted(t-85 for t in left)
    exterior = {p: p+85 for p in rows if p not in ring and p not in early and p < 78}
    exterior.update(zip(early, (1, 2, 3, 4, 86, 87, 88, 89)))
    exterior.update(zip(range(78, 86), sorted(p+85 for p in ring)))
    y = ring_shares(rows, slots, d, ring, left, exterior)
    risks = check_flow(rows, slots, d, m, y, list(range(103, 115)), 80)
    assert set(risks.values()) == {1}
    assert fixed_row_remainder(rows, slots, d, y) == sorted(left)
    fixed = [p+d[row.index(1)] for p, row in zip(rows, y) if 1 in row]
    assert [sum(v <= s for v in fixed) for s in (103, 107)] == [21, 23]
    print("80/81 tasks paired on the unit-segment graph, where cuts 103 and 107 conflict")
    check_global_calendar_cuts(ring, tuple(dj for dj in d[:4] for _ in range(2)), slots, fixed, left)

    tokens, neighbors = unit_segments(d, m, y)
    labels = {rows[i]: deadline for i, deadline in zip(unit_flow(neighbors), tokens)}
    before = calendar_slack(slots, labels)
    assert [s for s, slack in enumerate(before) if slack < 0] == [103, 104, 110]
    assert (labels[34], labels[42]) == (69, 85)
    labels[34], labels[42] = labels[42], labels[34]
    after = calendar_slack(slots, labels)
    assert [s for s in range(len(after)) if after[s] > before[s]] == list(range(103, 111))
    assert [s for s in range(len(after)) if after[s] < before[s]] == list(range(119, 127))
    assert min(after) >= 0
    verify_labeled_schedule(slots, labels)
    print("all 81 tasks scheduled after exchanging the deadline labels on days 34 and 42")


def check_earlier_slack():
    for k in range(3, 17):
        a, b = 3*k, 4*k
        rows, slots = canonical_days([a]*3+[b]*(b-4))
        labels = {p: a if a-2 <= p <= a else b for p in rows}
        s = 6*k
        before = calendar_slack(slots, labels)
        assert min(i for i, slack in enumerate(before) if slack < 0) == s
        if k == 3:
            wrong = labels.copy()
            wrong[6], wrong[9] = wrong[9], wrong[6]
            assert calendar_slack(slots, wrong)[17:19] == [-1, 0]
        labels[2*k], labels[a-2] = labels[a-2], labels[2*k]
        after = calendar_slack(slots, labels)
        assert min(after) >= 0 and after[s] == before[s]+1
        assert [i for i in range(s) if after[i] < before[i]] == list(range(5*k, s-2))
        verify_labeled_schedule(slots, labels)
    print("two-deadline exchanges using earlier capacity verified for k = 3 through 16")


def check_neutral_exchanges():
    for h in range(3, 17):
        short, medium = 2*h, 2*h+2
        rows, slots = canonical_days([short]*h+[medium]*(h+1)+[medium+1])
        short_rows = {*range(3, 2*h, 2), 2*h}
        labels = {p: short if p in short_rows else medium for p in rows}
        labels[rows[-1]] = medium+1
        for p in range(3, 2*h, 2):
            before = calendar_slack(slots, labels)
            assert [u for u, slack in enumerate(before) if slack < 0] == [4*h]
            labels[p-1], labels[p] = labels[p], labels[p-1]
        assert {p for p in rows if labels[p] == short} == set(range(2, 2*h+1, 2))
        assert min(calendar_slack(slots, labels)) >= 0
        verify_labeled_schedule(slots, labels)
    print("three-deadline schedules requiring neutral preparations verified for h = 3 through 16")


def check_one_cut():
    d, m = (8, 10, 11), (2, 1, 7)
    rows, slots = canonical_days([v for v, k in zip(d, m) for _ in range(k)])
    first = (2, 2, 1, 2, 2, 0, 0, 2, 2, 2)
    second = (2, 2, 2, 1, 0, 0, 2, 2, 2, 2)
    y = [[Fraction((a == j)+(b == j), 2) for j in range(len(d))] for a, b in zip(first, second)]
    assert check_flow(rows, slots, d, m, y, [15], 10) == {15: 1}
    print("10/10 tasks paired after minimizing the number due on or before day 15")


if __name__ == "__main__":
    check_four_deadlines()
    check_five_deadlines()
    check_one_cut()
    check_earlier_slack()
    check_neutral_exchanges()
