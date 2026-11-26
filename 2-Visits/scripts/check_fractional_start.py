"""Verify the supporting faces and the four-deadline unit-density family."""
from bisect import bisect_left
from fractions import Fraction
from itertools import accumulate
from math import gcd

from cycle_rounding import min_assignment, quota_matching
from two_visits import canonical_days, valid


def grade_board(rows, slots, periods):
    return [[bisect_left(periods, max(p, t-p)) for t in slots] for p in rows]


def weighted_matching(grades, weights):
    """Maximize a positive integer weighted sum of cumulative counts."""
    n = len(grades)
    costs = [0, *accumulate(weights), (n+1)*(1+sum(weights))]
    columns = min_assignment([[costs[g] for g in row] for row in grades])
    histogram = [0]*(len(weights)+1)
    for i, j in enumerate(columns):
        grade = grades[i][j]
        assert grade < len(histogram), "no perfect matching using the largest deadline"
        histogram[grade] += 1
    return tuple(accumulate(histogram))[:-1], columns


def weight_for_threshold(grades, quota, h):
    """Find a supporting price for R_h >= quota[h], starting with equal weights."""
    n, k = len(grades), len(quota)
    left, _ = weighted_matching(grades, [n+1+(j == h) for j in range(k)])
    if left[h] >= quota[h]:
        return (1,)*k
    right, _ = weighted_matching(grades, [1+(k*n+1)*(j == h) for j in range(k)])
    if right[h] < quota[h]:
        return None
    while True:
        rise, loss = right[h]-left[h], sum(left)-sum(right)
        weights = tuple(rise+loss*(j == h) for j in range(k))
        middle, _ = weighted_matching(grades, weights)
        if rise*(sum(middle)-sum(left))+loss*(middle[h]-left[h]) == 0:
            divisor = gcd(*weights)
            return tuple(w//divisor for w in weights)
        assert left[h] < middle[h] < right[h]
        if middle[h] < quota[h]:
            left = middle
        else:
            right = middle


def face_extrema(grades, weights):
    """Lexicographically optimize each count within the given optimal face."""
    n = len(grades)
    lower, upper = [], []
    for j in range(len(weights)):
        base = [(n+1)*w for w in weights]
        lower.append(weighted_matching(grades, [v-(i == j) for i, v in enumerate(base)])[0][j])
        upper.append(weighted_matching(grades, [v+(i == j) for i, v in enumerate(base)]))
    return tuple(lower), upper


def verify_word(deadlines, pairs):
    rows = sorted(pairs, key=lambda p: max(p, pairs[p]-p))
    word = [-1]*(2*len(deadlines))
    for job, p in enumerate(rows):
        word[p-1] = word[pairs[p]-1] = job
    assert valid(deadlines, word)


def check_faces():
    cases = [
        ((34, 36, 40, 42), (17, 3, 10, 7), (1, 1, 1), (29, 31, 35)),
        ((68, 69, 71, 72, 85), (10, 2, 2, 2, 65), (1, 1, 1, 1), (28, 28, 34, 35)),
        ((45, 48, 50, 52), (3, 16, 5, 26), (3, 2, 2), (2, 22, 32)),
    ]
    for periods, counts, expected_weights, expected_lower in cases:
        deadlines = [d for d, m in zip(periods, counts) for _ in range(m)]
        rows, slots = canonical_days(deadlines)
        grades = grade_board(rows, slots, periods)
        quota = tuple(accumulate(counts))[:-1]
        weights = (1,)*len(quota)
        profile, columns = weighted_matching(grades, weights)
        missing = [j for j, q in enumerate(quota) if profile[j] < q]
        if missing:
            h, = missing
            weights = weight_for_threshold(grades, quota, h)
        assert weights == expected_weights
        lower, upper = face_extrema(grades, weights)
        assert lower == expected_lower
        at_risk = [j for j, q in enumerate(quota) if lower[j] < q]
        if at_risk:
            h, = at_risk
            profile, columns = upper[h]
            assert profile[h] >= quota[h]
        verify_word(deadlines, {p: slots[j] for p, j in zip(rows, columns)})
        print(f"{len(rows)} tasks, weights {weights}, minima {lower}, schedule {profile}")


def check_family():
    for g in range(1, 12):
        periods = tuple(g*d for d in (45, 48, 50, 52))
        counts = tuple(g*m for m in (3, 16, 5, 26))
        assert sum(Fraction(m, d) for d, m in zip(periods, counts)) == 1
        deadlines = [d for d, m in zip(periods, counts) for _ in range(m)]
        rows, slots = canonical_days(deadlines)
        for copies_b in (0, (g+1)//2, g):
            pairs = dict(zip(rows, slots))
            for p, t in zip(range(5, 10), (55, 56, 57, 53, 54)):
                for r in range(1, copies_b+1):
                    pairs[g*(p-1)+r] = g*(t-1)+r
            assert sorted(pairs.values()) == slots
            profile = tuple(sum(max(p, t-p) <= d for p, t in pairs.items()) for d in periods)
            assert profile == (2*g+2*copies_b, 46*g-3*copies_b, 48*g, 50*g)
            assert 2*sum(profile[:-1])+profile[0] == 194*g
            if copies_b == (g+1)//2:
                assert sum(profile[:-1]) == 191*g//2
                verify_word(deadlines, pairs)
    print("scaled pairings, density and integer optimum witnesses verified for g = 1 through 11")


def check_prefix_hulls():
    rings = [
        ((34, 36, 40), (7, 9, 15, 21, 27, 25, 19, 13), (43, 51, 57, 63, 67, 59, 53, 47),
         -1, (15, 16, 24), (15, 17, 28)),
        ((68, 69, 71, 72), (34, 35, 38, 41, 44, 43, 40, 37), (103, 107, 110, 113, 115, 111, 108, 105),
         -1, (8, 8, 8, 8), (8, 9, 12, 16)),
        ((45, 48, 50), (5, 6, 7, 8, 9), (53, 54, 55, 56, 57),
         2, (2, 41, 43), (2, 43, 48)),
    ]
    for thresholds, rows, left, shift, fixed, expected in rings:
        right = left[shift:]+left[:shift]
        caps = [max(a, b) for a, b in zip(left, right)]
        minima = []
        for d, outside in zip(thresholds, fixed):
            cost = [[int(max(p, t-p) <= d) if t <= cap else len(rows)+1 for t in sorted(left)]
                    for p, cap in zip(rows, caps)]
            columns = min_assignment(cost)
            minima.append(outside+sum(cost[i][j] for i, j in enumerate(columns)))
        assert tuple(minima) == expected
    print("row-prefix minima checked for all three fractional cycles")


def check_block_cut():
    periods, counts = (6, 7, 8, 10, 11, 12), (1, 1, 2, 1, 1, 2)
    for g in (1, 3, 11):
        deadlines = [g*d for d, m in zip(periods, counts) for _ in range(g*m)]
        rows, slots = canonical_days(deadlines)
        cuts = [k for k in range(1, len(rows)) if deadlines[k-1] < rows[k]]
        assert cuts == [4*g]
        pairs = {}
        for first, last in zip([0]+cuts, cuts+[len(rows)]):
            ds = deadlines[first:last]
            levels = sorted(set(ds))
            grades = grade_board(rows[first:last], slots[first:last], levels)
            quota = (ds.count(levels[0]), sum(d <= levels[1] for d in ds))
            for p, (j, _) in zip(rows[first:last], quota_matching(grades, quota)):
                pairs[p] = slots[first+j]
        verify_word(deadlines, pairs)
    print("six deadlines in one consecutive row interval verified with two independent blocks")


def check_extra_middle_row():
    for periods, counts in [
        ((42, 54, 56, 60), (9, 36, 2, 5)),
        ((40, 56, 60, 63), (12, 32, 2, 6)),
    ]:
        a, b, c, d = periods
        x, y, z, w = counts
        deadlines = [deadline for deadline, m in zip(periods, counts) for _ in range(m)]
        n = len(deadlines)
        rows, slots = canonical_days(deadlines)
        assert sum(Fraction(m, deadline) for deadline, m in zip(periods, counts)) == 1
        surplus = [sum(p <= deadline for p in rows) - demand
                   for deadline, demand in zip(periods, accumulate(counts))]
        assert surplus[1] == 1 and min(surplus[:3]) > 0
        assert x > d-n and a < 2*n-d and b > n

        split = x+y+1
        early = quota_matching(grade_board(rows[:split], slots[:split], (a, b, d)), (x, x+y))
        assert early is not None
        pairs = {p: slots[j] for p, (j, _) in zip(rows[:split], early)}
        for p, t, deadline in zip(rows[split:], slots[split:], [c]*z + [d]*(w-1)):
            assert p <= deadline and p+deadline >= 2*n
            pairs[p] = t
        verify_word(deadlines, pairs)
    print("both density-one schedules with one extra row at the middle deadline verified")


def check_middle_rotations():
    cases = [
        ((42, 54, 56, 60), (9, 36, 2, 5), 1),
        ((35, 40, 41, 42), (8, 27, 2, 2), 2),
        ((62, 85, 90, 93), (18, 51, 6, 4), 2),
        ((111, 115, 117, 118), (4, 105, 1, 5), 3),
    ]
    for periods, counts, surplus in cases:
        deadlines = [d for d, m in zip(periods, counts) for _ in range(m)]
        rows, slots = canonical_days(deadlines)
        n = len(rows)
        a, b, _, d = periods
        x, y, _, _ = counts
        h = d-n
        assert sum(Fraction(m, d) for m, d in zip(counts, periods)) <= 1
        assert sum(p <= b for p in rows)-x-y == surplus
        assert rows == list(range(h+1, d+1))
        alpha, beta = n-h-a, b-(n-h)
        assert min(x-h, alpha, beta) > 0

        # Indices here start at zero and include the h pairs using early slots.
        assigned = slots.copy()
        short_rows = set(range(h))
        first = h
        while len(short_rows) < x:
            size = min(beta, x-len(short_rows))
            last = first+alpha+size
            assigned[first:last] = slots[first+size:last]+slots[first:first+size]
            short_rows.update(range(first+alpha, last))
            assert rows[last-1] <= a
            first = last
        remaining = iter(range(x, n))
        short = iter(range(x))
        word = [-1]*(2*n)
        for i, (p, t) in enumerate(zip(rows, assigned)):
            job = next(short) if i in short_rows else next(remaining)
            assert p <= deadlines[job] and t <= p+deadlines[job]
            word[p-1] = word[t-1] = job
        assert sorted(assigned) == slots and valid(deadlines, word)
    print("middle-surplus rotations verified, including two blocks and b = n")


if __name__ == "__main__":
    check_faces()
    check_family()
    check_prefix_hulls()
    check_block_cut()
    check_extra_middle_row()
    check_middle_rotations()
