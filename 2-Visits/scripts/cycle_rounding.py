"""Exact three-deadline 2-Visits scheduling by weighted assignment and cycle rounding."""
import argparse
from math import gcd

from two_visits import canonical_days, valid


def score(matching):
    """Rows store (column, assigned grade). Grades 0, 1, 2 mean short, medium, long."""
    return (sum(grade == 0 for _, grade in matching),
            sum(grade <= 1 for _, grade in matching))


def meets(point, quota):
    return point[0] >= quota[0] and point[1] >= quota[1]


def segment_meets(left, right, quota):
    if meets(left, quota) or meets(right, quota):
        return True
    if left[0] > right[0]:
        left, right = right, left
    x, k = quota
    if not (left[0] < x < right[0] and left[1] > k > right[1]):
        return False
    return (right[0]-x)*left[1] + (x-left[0])*right[1] >= (right[0]-left[0])*k


def alternating_cycles(left, right):
    owner = {column: row for row, (column, _) in enumerate(left)}
    seen = set()
    for start, edge in enumerate(left):
        if start in seen or edge[0] == right[start][0]:
            continue
        cycle = []
        row = start
        while row not in seen:
            seen.add(row)
            cycle.append(row)
            row = owner[right[row][0]]
        yield cycle


def cut_indices(cycle, left, right, rise, fall):
    """Find equal determinant heights, or heights one apart for a primitive displacement."""
    positions = {}
    height = 0
    for i, row in enumerate(cycle):
        if height in positions:
            return positions[height], i
        positions[height] = i
        old, new = left[row][1], right[row][1]
        height += fall*((new == 0) - (old == 0)) + rise*((new <= 1) - (old <= 1))
    if gcd(rise, fall) == 1:
        for h, i in positions.items():
            if h+1 in positions:
                return i, positions[h+1]
    raise AssertionError("triangular-lattice cut not found")


def round_cycle(left, right, quota):
    """Round a quota-feasible segment. The endpoints differ on one alternating cycle."""
    while True:
        a, b = score(left), score(right)
        if meets(a, quota):
            return left
        if meets(b, quota):
            return right
        if a[0] > b[0]:
            left, right, a, b = right, left, b, a
        cycle, = alternating_cycles(left, right)
        neutral = next((i for i, row in enumerate(cycle) if left[row][1] == right[row][1]), None)
        if neutral is not None:
            # Fix this row to its later slot in both matchings. The other row moves earlier.
            row = cycle[neutral]
            if left[row][0] < right[row][0]:
                left = left.copy()
                other = cycle[(neutral+1) % len(cycle)]
                left[other] = (left[row][0], left[other][1])
                left[row] = right[row]
            else:
                right = right.copy()
                other = cycle[neutral-1]
                right[other] = (right[row][0], right[other][1])
                right[row] = left[row]
            continue
        start, stop = cut_indices(cycle, left, right, b[0]-a[0], a[1]-b[1])
        if left[cycle[start]][0] > left[cycle[stop]][0]:
            start, stop = stop, start
        arc = cycle[start:stop] if start < stop else cycle[start:] + cycle[:stop]
        hybrid = left.copy()
        for row in arc:
            hybrid[row] = right[row]
        last = cycle[stop]
        hybrid[last] = (left[cycle[start]][0], left[last][1])
        if segment_meets(a, score(hybrid), quota):
            right = hybrid
        else:
            left = hybrid


def min_assignment(cost):
    """Hungarian algorithm for a square integer cost matrix, one column per row."""
    n = len(cost)
    row_price, col_price = [0]*(n+1), [0]*(n+1)
    owner, previous = [0]*(n+1), [0]*(n+1)
    for row in range(1, n+1):
        owner[0] = row
        column = 0
        slack = [float("inf")]*(n+1)
        in_tree = [False]*(n+1)
        while owner[column]:
            in_tree[column] = True
            active = owner[column]
            delta = float("inf")
            for j in range(1, n+1):
                if in_tree[j]:
                    continue
                reduced = cost[active-1][j-1] - row_price[active] - col_price[j]
                if reduced < slack[j]:
                    slack[j], previous[j] = reduced, column
                if slack[j] < delta:
                    delta, next_column = slack[j], j
            for j in range(n+1):
                if in_tree[j]:
                    row_price[owner[j]] += delta
                    col_price[j] -= delta
                else:
                    slack[j] -= delta
            column = next_column
        while column:
            prior = previous[column]
            owner[column] = owner[prior]
            column = prior
    result = [0]*n
    for j in range(1, n+1):
        result[owner[j]-1] = j-1
    return result


def quota_matching(grades, quota):
    """Three grades per row, in nondecreasing column order. Grade 3 means forbidden."""
    n = len(grades)

    def weighted(short_weight, medium_weight):
        costs = (0, short_weight, short_weight+medium_weight,
                 (n+1)*(short_weight+medium_weight+1))
        columns = min_assignment([[costs[g] for g in row] for row in grades])
        return [(j, grades[i][j]) for i, j in enumerate(columns)]

    left = weighted(1, n+1)  # Maximize S, breaking ties on R.
    if any(g == 3 for _, g in left):
        return None
    right = weighted(n+1, 1)  # Maximize R, breaking ties on S.
    while True:
        a, b = score(left), score(right)
        if meets(a, quota):
            return left
        if meets(b, quota):
            return right
        if not (a[0] < quota[0] <= b[0] and a[1] >= quota[1] > b[1]):
            return None
        rise, fall = b[0]-a[0], a[1]-b[1]
        middle = weighted(fall, rise)
        r, s = score(middle)
        if fall*(r-a[0]) + rise*(s-a[1]) == 0:
            break  # Both endpoints maximize the same linear form.
        if r < quota[0]:
            left = middle
        else:
            right = middle
    if not segment_meets(a, b, quota):
        return None
    # Flipping individual cycles between two optimal matchings keeps their common weight.
    current = left
    for cycle in alternating_cycles(left, right):
        following = current.copy()
        for row in cycle:
            following[row] = right[row]
        if score(following)[0] >= quota[0]:
            return round_cycle(current, following, quota)
        current = following
    raise AssertionError("supporting face did not cross the short quota")


def schedule(deadlines):
    if not deadlines:
        return []
    periods = sorted(set(deadlines))
    if periods[0] <= 0 or len(periods) > 3:
        raise ValueError("expected positive deadlines with at most three distinct values")
    tasks = sorted(range(len(deadlines)), key=deadlines.__getitem__)
    days = canonical_days([deadlines[i] for i in tasks])
    if days is None:
        return None
    anchor, free = days
    grades = [[next((g for g, d in enumerate(periods) if p <= d and t <= p+d), 3)
               for t in free] for p in anchor]
    quota = (deadlines.count(periods[0]), sum(d in periods[:2] for d in deadlines))
    matching = quota_matching(grades, quota)
    if matching is None:
        return None
    word = [-1]*(2*len(tasks))
    for task, row in zip(tasks, sorted(range(len(tasks)), key=lambda i: matching[i][1])):
        column, _ = matching[row]
        word[anchor[row]-1] = word[free[column]-1] = task
    if not valid(deadlines, word):
        raise AssertionError("returned word violates a deadline")
    return word


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("deadlines", type=int, nargs="+", help="one deadline per task")
    args = parser.parse_args()
    word = schedule(args.deadlines)
    print("infeasible" if word is None else " ".join(str(task) for task in word))
