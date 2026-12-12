"""Exact 3-Visits with one binary-encoded bulk multiplicity and k named jobs."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Calendar:
    """A schedule with implicit bulk jobs and explicit triples for the remaining labels.

    Each column in the inclusive pinned ranges gives one job its visits on
    days p, p+period, p+2*period. Label those jobs first in ascending column
    order. The triples that follow are in input label order: other bulk jobs
    first, then the exceptional jobs. Unused days may be deleted.
    """

    period: int
    pinned_ranges: tuple[tuple[int, int], ...]
    triples: tuple[tuple[int, int, int], ...]


def _potentials(size, edges, old):
    """Extend feasible integer potentials, or return None on a negative cycle."""
    distance = list(old)
    for _ in range(size):
        changed = False
        for source, dest, limit in edges:
            if distance[dest] > distance[source] + limit:
                distance[dest] = distance[source] + limit
                changed = True
        if not changed:
            return distance
    return None


def _search(slots, deadlines, columns, period):
    """Each slot (v,t) represents the day p[v]+t, with p[0] fixed to zero."""
    size = columns + 1
    edges = [(i, i - 1, -1) for i in range(1, size)]
    if columns:
        edges.append((0, columns, period))
    initial = (0,) * size
    potential = _potentials(size, edges, initial)
    origin = (0, 0)
    # DFS stack holds lazy child iterators, so a successful early branch only
    # pays for siblings actually visited. There is no recursion-depth limit.
    def extensions(word, counts, last, bounds, point):
        vertex, offset = slots[len(word)]
        active = [i for i, count in enumerate(counts) if count < 3]
        # Every pending next visit is at least this late, irrespective of which
        # job takes the slot. These necessary bounds are shared by all children.
        limits = {}
        for i in active:
            prev, previous_offset = last[i]
            limit = deadlines[i] + previous_offset - offset
            if prev == vertex:
                if limit < 0:
                    return
            elif prev not in limits or limit < limits[prev]:
                limits[prev] = limit
        new_bounds = bounds + [(prev, vertex, limit) for prev, limit in limits.items()]
        if any(point[vertex] - point[prev] > limit for prev, limit in limits.items()):
            point = _potentials(size, new_bounds, point)
            if point is None:
                return
        active.sort(key=lambda i: point[last[i][0]] + last[i][1] + deadlines[i])
        unseen = set()
        for i in active:
            if counts[i] == 0:
                if deadlines[i] in unseen:
                    continue
                unseen.add(deadlines[i])
            new_counts, new_last = counts.copy(), last.copy()
            new_counts[i] += 1
            new_last[i] = (vertex, offset)
            yield word + (i,), new_counts, new_last, new_bounds, point

    state = ((), [0] * len(deadlines), [origin] * len(deadlines), edges, potential)
    stack = [iter([state])]
    while stack:
        child = next(stack[-1], None)
        if child is None:
            stack.pop()
            continue
        word, counts, last, bounds, point = child
        if len(word) == len(slots):
            p = [x - point[0] for x in point]
            visits = [[] for _ in deadlines]
            for label, (v, offset) in zip(word, slots):
                visits[label].append(p[v] + offset)
            return p[1:], tuple(tuple(triple) for triple in visits)
        stack.append(extensions(word, counts, last, bounds, point))
    return None


def solve(period, multiplicity, exceptions):
    """Return a compressed Calendar, or None iff the instance is infeasible.

    Input labels 0 through multiplicity-1 have the common period. Later labels
    have the individual periods in exceptions. No density assumption is used.
    Neither the calendar nor the search expands the common multiplicity.
    """
    exceptions = tuple(exceptions)
    if period < 1 or multiplicity < 0 or any(e < 1 for e in exceptions):
        raise ValueError("periods must be positive and multiplicity nonnegative")
    r = period - multiplicity
    if r < 0:
        return None
    # Each jth visit has happened by day j times its period.
    cuts = {j * e for e in {period, *exceptions} for j in (1, 2, 3)}
    for t in cuts:
        due = multiplicity * min(3, t // period) + sum(min(3, t // e) for e in exceptions)
        if due > t:
            return None

    k = len(exceptions)
    if r >= 3 * k:
        # Leave the first 3k days free and pin every ordinary job at the end of each row.
        slots = [(0, t) for t in range(1, 3 * k + 1)]
        solution = _search(slots, exceptions, 0, period)
        if solution is None:
            return None
        pinned = ((r + 1, period),) if multiplicity else ()
        return Calendar(period, pinned, solution[1])

    b = min(period, 3 * r, 3 * k)
    free_ordinary = b - r
    deadlines = (period,) * free_ordinary + exceptions
    total = 3 * len(deadlines)
    if b == period:
        # All columns are free and therefore have the forced positions 1,...,b.
        slots = [(0, t) for t in range(1, total + 1)]
        solution = _search(slots, deadlines, 0, period)
        return None if solution is None else Calendar(period, (), solution[1])
    slots = [(j + 1, row * period) for row in range(3) for j in range(b)]
    slots = slots[:total]
    slots.extend((0, 3 * period + j) for j in range(1, total - len(slots) + 1))
    solution = _search(slots, deadlines, b, period)
    if solution is None:
        return None
    free_columns, triples = solution
    left = 1
    pinned = []
    for column in free_columns + [period + 1]:
        if left < column:
            pinned.append((left, column - 1))
        left = column + 1
    return Calendar(period, tuple(pinned), triples)
