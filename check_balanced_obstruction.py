"""Replay the uneven calendars and exhaust the balanced phases for C - 2."""

from functools import cache
from itertools import combinations

from verify_theorems import verify_schedule


def legal(triple, deadline):
    a, b, c = triple
    return max(a, b - a, c - b) <= deadline


def can_complete(holes, f, e):
    """Try every placement of X and every partition of the rest into long triples."""
    assert len(holes) % 3 == 0
    long_masks = [[] for _ in holes]
    exception_masks = []
    for i, j, k in combinations(range(len(holes)), 3):
        triple = (holes[i], holes[j], holes[k])
        mask = (1 << i) | (1 << j) | (1 << k)
        if legal(triple, f):
            long_masks[k].append(mask)
        if legal(triple, e):
            exception_masks.append(mask)

    @cache
    def partition(mask):
        if mask == 0:
            return True
        return any(
            (mask & triple) == triple and partition(mask ^ triple)
            for triple in long_masks[mask.bit_length() - 1]
        )

    full = (1 << len(holes)) - 1
    return any(partition(full ^ triple) for triple in exception_masks)


def check_dates(d, short_columns, f, long_triples, e, exception):
    short_triples = [(c, c + d, c + 2 * d) for c in short_columns]
    triples = short_triples + long_triples + [exception]
    deadlines = [d] * len(short_columns) + [f] * len(long_triples) + [e]
    visits = sorted((day, label) for label, t in enumerate(triples) for day in t)
    assert [day for day, label in visits] == list(range(1, len(visits) + 1))
    verify_schedule(3, deadlines, [label for day, label in visits])


def check_even_phases(d, r, f, n, e):
    step = d // r
    assert step * r == d
    for p in range(1, step + 1):
        holes = list(range(p, 3 * d + 1, step))
        # After the short tasks retire every day is available.
        holes.extend(range(3 * d + 1, 3 * d + 3 * (n + 1) + 1))
        assert not can_complete(holes[:3 * (n + 1)], f, e)


def check():
    for h in range(1, 101):
        d, f, e = 10 * h, 19 * h, (95 * h + 3) // 4
        columns = [c for c in range(1, d + 1) if c not in (2 * h, 3 * h)]
        longs = [
            (2 * h, 13 * h, 30 * h + 2),
            (3 * h, 22 * h, 30 * h + 3),
            (12 * h, 30 * h + 1, 30 * h + 4),
        ]
        check_dates(d, columns, f, longs, e, (23 * h, 30 * h + 5, 30 * h + 6))
        if h <= 4:
            check_even_phases(d, 2, f, 3, e)

        d, f, e = 24 * h, 39 * h, 26 * h
        free = {4 * h, 8 * h, 11 * h, 15 * h}
        columns = [c for c in range(1, d + 1) if c not in free]
        longs = [
            (15 * h, 52 * h, 56 * h),
            (28 * h, 59 * h, 72 * h + 1),
            (32 * h, 63 * h, 72 * h + 3),
            (35 * h, 72 * h + 2, 72 * h + 4),
            (39 * h, 72 * h + 5, 72 * h + 6),
        ]
        check_dates(d, columns, f, longs, e, (4 * h, 8 * h, 11 * h))
        if h <= 4:
            check_even_phases(d, 4, f, 5, e)

    longs = [(1, 2, 3), (4, 13, 15), (8, 16, 22), (9, 19, 23), (10, 20, 24)]
    check_dates(6, [5, 6], 10, longs, 7, (7, 14, 21))
    for p in range(1, 4):
        short_dates = {c + row * 6 for c in (p, p + 3) for row in range(3)}
        holes = [t for t in range(1, 25) if t not in short_dates]
        assert len(holes) == 18
        assert not can_complete(holes, 10, 7)
        assert can_complete(holes, 10, 8)
    print("Verified 201 schedules, 110 failing phases and the small example's threshold 8.")


if __name__ == "__main__":
    check()
