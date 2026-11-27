"""Check the density-one classification and schedules for deadline span at most four."""

from collections import Counter
from fractions import Fraction
from itertools import combinations


def classify():
    residues = {}
    # Four dividers among sixteen positions give all weak compositions of 12.
    offsets = tuple(range(-2, 3))
    for n in range(12):
        residues[n] = set()
        for dividers in combinations(range(16), 4):
            bounds = (-1, *dividers, 16)
            share = tuple(right - left - 1 for left, right in zip(bounds, bounds[1:]))
            if not share[0] or not share[-1]:
                continue
            if sum(e * q for e, q in zip(offsets, share)):
                continue
            if all(q * (n + e) % 12 == 0 for e, q in zip(offsets, share)):
                residues[n].add(share)
    return residues


def new_tasks(offsets, types):
    start = len(offsets)
    offsets.extend(types)
    return list(range(start, len(offsets)))


def add_block(first, second, moves, offsets, types, order, move_groups):
    tasks = new_tasks(offsets, types)
    first.extend(tasks)
    second.extend(tasks[i] for i in order)
    for start, length in move_groups:
        moves[tasks[order[start]]] = length


def third_row(second, retired, late, moves):
    remaining = [task for task in second if task != retired]
    result = []
    used = set()
    i = 0
    while i < len(remaining):
        if i + 1 < len(remaining) and remaining[i + 1] in moves:
            start = remaining[i + 1]
            length = moves[start]
            result.extend(remaining[i + 1:i + 1 + length])
            result.append(remaining[i])
            used.add(start)
            i += length + 1
        else:
            result.append(remaining[i])
            i += 1
    assert used == set(moves)
    return result + [late]


def family_two_mod_twelve(k):
    assert k >= 1
    offsets = []
    a, c, u1, u2, v1, v2 = new_tasks(offsets, [-2, 1, 1, 1, 1, 1])
    first, second, moves = [a, u1, u2, a], [c, a, u1, u2], {}
    if k % 2:
        singles, pairs, mixed = 2 * k - 2, (3 * k + 1) // 2, 0
    else:
        singles, pairs, mixed = 2 * k - 3, 3 * k // 2, 1
    for _ in range(singles):
        add_block(first, second, moves, offsets, [1, 1, -2], [2, 0, 1], [(0, 1)])
    for _ in range(pairs):
        add_block(first, second, moves, offsets, [2, 2, -2, -2], [2, 3, 0, 1], [(0, 2)])
    for _ in range(mixed):
        add_block(first, second, moves, offsets, [1, 2, -2, 1, -2], [2, 0, 4, 1, 3],
                  [(0, 1), (2, 1)])
    first.extend([v1, v2])
    second.extend([v1, v2])
    return offsets, first + second + third_row(second, a, c, moves)


def family_ten_mod_twelve(k):
    assert k >= 0
    offsets = []
    a, x, u, c, v = new_tasks(offsets, [-2, 2, -1, 2, 2])
    first, second, moves = [a, x, a, u], [a, c, u, x], {}
    pairs, mixed = divmod(3 * k + 1, 2)
    ones = 2 * k + 1 - mixed
    for _ in range(pairs):
        add_block(first, second, moves, offsets, [2, 2, -2, -2], [2, 3, 0, 1], [(0, 2)])
    for _ in range(ones):
        add_block(first, second, moves, offsets, [2, -1, -1], [1, 2, 0], [])
    for _ in range(mixed):
        add_block(first, second, moves, offsets, [2, -1, 2, -2, -1], [1, 3, 0, 4, 2],
                  [(0, 2)])
    first.append(v)
    second.append(v)
    return offsets, first + second + third_row(second, a, c, moves)


def verify(k, constructor, n, expected):
    offsets, schedule = constructor(k)
    assert len(offsets) == n and Counter(offsets) == expected
    assert sum(Fraction(m, n + e) for e, m in expected.items()) == 1
    assert len(schedule) == 3 * n
    visits = [[] for _ in offsets]
    for day, task in enumerate(schedule, 1):
        assert 0 <= task < n
        visits[task].append(day)
    for e, dates in zip(offsets, visits):
        assert len(dates) == 3
        assert max(b - a for a, b in zip([0, *dates], dates)) <= n + e


def main():
    endpoint = (6, 0, 0, 0, 6)
    neutral = (3, 0, 6, 0, 3)
    first = (5, 0, 0, 4, 3)
    second = (3, 4, 0, 0, 5)
    actual = classify()
    for r in range(12):
        expected = set()
        if r % 2 == 0:
            expected.add(endpoint)
        if r % 4 == 2:
            expected.add(neutral)
        if r == 2:
            expected.add(first)
        if r == 10:
            expected.add(second)
        assert actual[r] == expected

    for k in range(1, 101):
        verify(k, family_two_mod_twelve, 12 * k + 2,
               {-2: 5 * k, 1: 4 * k + 1, 2: 3 * k + 1})
    for k in range(101):
        verify(k, family_ten_mod_twelve, 12 * k + 10,
               {-2: 3 * k + 2, -1: 4 * k + 3, 2: 5 * k + 5})
    print("Checked all 12 residue classes and 201 schedules (largest n = 1210).")


if __name__ == "__main__":
    main()
