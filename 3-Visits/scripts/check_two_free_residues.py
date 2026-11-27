"""Verify three visits with two free columns and one exceptional deadline."""

from collections import Counter


def ceildiv(a, b):
    return (a + b - 1) // b


def verify(d, f, n, e, columns, events):
    assert len(set(columns)) == 2 and all(1 <= c <= d for c in columns)
    visits = [(c + row * d, c) for c in range(1, d + 1) if c not in columns
              for row in range(3)]
    visits.extend(events)
    visits.sort()
    assert len(set(day for day, _ in visits)) == len(visits)
    last, count = {}, Counter()
    for day, label in visits:
        limit = d if isinstance(label, int) else e if label == 'X' else f
        assert 0 < day - last.get(label, 0) <= limit, (d, f, n, e, label, day)
        last[label] = day
        count[label] += 1
    assert len(count) == d - 2 + n + 1 and all(c == 3 for c in count.values())


def short_range(d, f, n, e):
    if n == 3:
        if f < 2 * d:
            a = 2 * d - f
            p, q, head, tail = a + 1, 2 * a + 1, 'BCDBCX', 'DBCDXX'
        elif f == 2 * d:
            p, q, head, tail = 1, 2, 'BCDXBC', 'DXBCDX'
        elif f == 2 * d + 1:
            p, q, head, tail = d // 2, d, 'BCXDBX', 'CDBXCD'
        else:
            p, q, head, tail = 1, 2, 'XXXBCD', 'BCDBCD'
    elif n == 4:
        s = f - 2 * d
        if 3 * s < d + 2:
            p, q, head, tail = d - 1, d, 'BCDEBX', 'CDEBXCDEX'
        else:
            q = max(d + 2 - s, 2 * d + 1 - e)
            p = max(1, q - s)
            head, tail = 'BCDXEB', 'XCDEBXCDE'
    else:
        assert n == 5
        s = 3 * d - f
        p, q, head, tail = 1, s + 1, 'BCDEFB', 'CDEFBXXXCDEF'
    holes = [c + row * d for row in range(3) for c in (p, q)]
    events = list(zip(holes, head)) + list(enumerate(tail, 3 * d + 1))
    return (p, q), events


def long_range(d, f, n, e):
    labels = [f'B{i}' for i in range(n)]
    if n + 3 <= ceildiv(2 * f, d):
        columns = (1, 1 + d // 2)
        holes = [1 + j * d // 2 for j in range(3 + 3 * n)]
        return columns, list(zip(holes, ['X'] * 3 + labels * 3))

    columns = (1, 2)
    if e >= f:
        firsts, dates_x, start = labels + ['X'], [], f + 1
    elif f - 3 * (d - 2) >= n + 3:
        firsts, dates_x, start = labels, [1, 2, d + 1], f + 1
    else:
        mid = 1 + f // 2
        residue = (mid - 1) % d + 1
        columns = (1, residue if residue != 1 else 2)
        firsts, dates_x, start = labels, [1, mid, f + 1], f + 2
    holes = [t for t in range(1, f + 1) if t not in dates_x and
             (t > 3 * d or (t - 1) % d + 1 in columns)]
    assert len(holes) >= len(firsts)
    events = list(zip(holes, firsts)) + list(enumerate(firsts * 2, start))
    events += [(t, 'X') for t in dates_x]
    return columns, events


def check():
    checked = 0
    for d in range(3, 61):
        for f in range(d, 5 * d + 1):
            for n in range(3, ceildiv(2 * f, d)):
                smallest = ceildiv(d * f, 2 * f - n * d)
                constructor = short_range if f < 3 * d else long_range
                for e in sorted({max(smallest, limit) for limit in (1, f-1, f, f+1, 3*d)}):
                    columns, events = constructor(d, f, n, e)
                    verify(d, f, n, e, columns, events)
                    checked += 1
    print(f'Verified {checked} schedules at their actual calendar dates.')


if __name__ == '__main__':
    check()
