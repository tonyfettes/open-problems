#!/usr/bin/env python3
"""Independent local search for hall_first_promotion.md. Run without -O."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product


def legal(row, a):
    x, y, z = sorted(row)
    return 0 < x < y < z and max(x, y-x, z-y) <= a


def normalize(a, relaxed, others):
    """Project away the longer rows. Their dates form the complement."""
    x, y, hole = relaxed
    rows = list(others)
    if x == a+1 and y == 2*a+2:
        kind = 'exceptional'
        x = max(set(range(1, a+1)) - {min(row) for row in rows})
        for j, row in enumerate(rows):
            if x in row:
                rows[j] = (row - {x}) | {a+1}
                assert legal(rows[j], a)
                break
    elif x > a:
        kind = 'late'
    elif y-x > a:
        kind = 'gap'
    else:
        kind = 'legal'
    return kind, (frozenset((x, y)), *rows), hole


def moves(state, a):
    pair, *rows = state
    for i, row in enumerate(rows):
        for t in row:
            full = pair | {t}
            if legal(full, a):
                yield (row - {t}, *rows[:i], full, *rows[i+1:])
    for i, j in combinations(range(len(rows)), 2):
        for u, v in product(rows[i], rows[j]):
            left, right = (rows[i] - {u}) | {v}, (rows[j] - {v}) | {u}
            if legal(left, a) and legal(right, a):
                updated = rows.copy()
                updated[i], updated[j] = left, right
                yield (pair, *updated)


def check(a, relaxed, others, stats):
    kind, start, hole = normalize(a, relaxed, others)
    occupied = frozenset().union(*start)
    assert len(occupied) == 3*len(start)-1 and hole not in occupied
    longer = set(range(1, 3*a+1)) - occupied - {hole}
    need = a-len(start) + (-1 if kind == 'exceptional' else 1)
    queue, seen = deque([start]), {start}
    while queue:
        state = queue.popleft()
        if legal(state[0] | {hole}, a) or sum(
                legal(state[0] | {v}, a) for v in longer) >= need:
            stats[kind] += 1
            stats['needed moves'] += int(start != state)
            return
        for other in moves(state, a):
            if other not in seen:
                seen.add(other)
                queue.append(other)
    raise AssertionError((a, relaxed, others))


def projected_tests():
    stats = Counter()
    for a in (6, 7):
        full = [frozenset(t) for t in combinations(range(1, 3*a+1), 3)
                if legal(t, a)]
        for x, gap, last in product(range(1, a+2), repeat=3):
            relaxed = (x, x+gap, x+gap+last)
            check(a, relaxed, (), stats)
            if a == 7:
                for row in full:
                    if row.isdisjoint(relaxed):
                        check(a, relaxed, (row,), stats)
    print('Projected starts', dict(stats))


def exceptional_trace():
    # Eight-day minimum, three minimum tasks. A longer task moves 6 to 9.
    # Replay the borrow, swap, return twice, even if other donors suffice.
    a = 8
    kind, state, hole = normalize(a, (9, 18, 27),
                                 (frozenset((7, 10, 16)), frozenset((8, 11, 17))))
    assert kind == 'exceptional' and hole == 27
    for target in [
        ((8, 17), (7, 10, 16), (6, 11, 18)),
        ((8, 17), (6, 10, 16), (7, 11, 18)),
        ((7, 18), (6, 10, 16), (8, 11, 17)),
        ((6, 16), (7, 10, 18), (8, 11, 17)),
        ((6, 16), (8, 10, 18), (7, 11, 17)),
        ((8, 18), (6, 10, 16), (7, 11, 17)),
    ]:
        nxt = tuple(map(frozenset, target))
        assert nxt in moves(state, a)
        state = nxt
    print('Exceptional trace: two increases, six legal moves')


def boundary_tests():
    for a in range(12, 16):
        k = a-4
        assert Fraction(k, a) + Fraction(31-k, 60+k) > 1
    count = 0
    for d in range(3, 18):
        for row in combinations(range(1, 3*d+1), 3):
            if legal(row, d):
                for u in row:
                    for v in range(u+1, d):
                        if v not in row:
                            assert legal((set(row) - {u}) | {v}, d)
                            count += 1
    print('Boundary inequalities: 4, early replacements:', count)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    projected_tests()
    exceptional_trace()
    boundary_tests()
