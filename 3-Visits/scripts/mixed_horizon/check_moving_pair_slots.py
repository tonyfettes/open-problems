#!/usr/bin/env python3
"""Check the two exact costs of moving the free dates in moving_pair_slots.md."""

import argparse
from collections import Counter
from fractions import Fraction

from check_second_visit_exchange import audit, core, restore


def dates(r, phase, skip):
    w = r*r
    rows = list(range(phase, 3*w+1, r))
    if skip:
        assert phase >= 2
        return [0, 1, *rows, 3*w+2, 3*w+3]
    return [0, *rows, 3*w+1, 3*w+2, 3*w+3]


def prices(r, b, a, big, stats):
    for phase in range(1, r+1):
        for skip in range(1+(phase > 1)):
            y = dates(r, phase, skip)
            c = b-2+skip
            assert y[b+2] >= big+3
            assert sorted(min(j-b+1, c) for j in range(b+2, 2*b+1)) == [
                min(k, c) for k in range(3, b+2)]
            for k in range(1, b+2):
                for j in range(b+2, 2*b+1):
                    for d in (a, big):
                        # Distances needed to satisfy the first and gap
                        # bounds in isolation, hence lower bounds on e_k+e_j.
                        cost = max(0, y[k]-d, y[j]-y[k]-d)
                        price = min(j-b+1, c)+(d == a and k != c+1)
                        assert price <= min(k, c)+cost
                        stats["price comparisons"] += 1


def calendar(r, ell, big_move, replay, stats):
    w = r*r
    b = (3*r+3)//2
    a, big = (b-1)*r-1, b*r-1
    h = (ell+1)*r
    phase = 2 if big_move else 3
    y = dates(r, phase, True)
    z = y.copy()
    moved = {}
    if big_move:
        z[b+2] -= 3
        moved = {p: p+1 for p in range(z[b+2], y[b+2])}
        pairs = [(1, 2, a), (3, 4, a), (b+2, 2*b, big)]
        pairs += [(k, k+b-2, a if k <= ell+2 else big) for k in range(5, b+2)]
    else:
        for k in range(3, ell+1):
            z[k] += 1
            moved[z[k]] = y[k]
        pairs = [(1, 2, a)]
        pairs += [(k, k+b-1, a if k <= ell or k == b else big)
                  for k in range(3, b+2)]
    assert sum(abs(p-q) for p, q in zip(y, z, strict=True)) == (3 if big_move else ell-2)
    assert len(pairs) == b and sum(d == a for _, _, d in pairs) == ell
    assert sorted(x for i, j, _ in pairs for x in (i, j)) == list(range(1, 2*b+1))
    assert z == sorted(set(z))
    for i, j, d in pairs:
        assert 1 <= z[i] <= d and 1 <= z[j]-z[i] <= d
    assert sorted(z + list(moved.values())) == sorted(y + list(moved))
    targets = {(x-1) % w + 1 for x in moved}
    assert len(targets) == len(moved) and 1 not in targets
    assert all(2 <= x <= 3*w and x % r != phase for x in moved)
    assert 1+len(targets) <= h
    stats["three days" if big_move else "unit"] += 1
    if not replay:
        return
    cols = [x for x in range(2, w+1) if x % r != phase and x not in targets]
    rows = [(x, x+w, x+2*w) for x in cols]
    rows += [tuple(moved.get(x+i*w, x+i*w) for i in range(3)) for x in sorted(targets)]
    rows.append((w+1, 2*w+1, 3*w+1))
    rows.extend((z[i], z[j]) for i, j, _ in sorted(pairs, key=lambda p: p[2]))
    ds = [w]*(w-r-h)+[w+1]*h+[a]*ell+[big]*(b-ell)
    counts, tail = core(ds)
    assert counts == [3]*(w-r)+[2]*b
    audit(rows, ds, counts)
    restore(ds, rows, tail, Counter())
    stats["restored"] += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=19)
    parser.add_argument("--restore", type=int, default=11)
    args = parser.parse_args()
    stats = Counter()
    for r in range(7, args.limit+1, 2):
        w = r*r
        b = (3*r+3)//2
        a, big = (b-1)*r-1, b*r-1
        if r <= args.restore:
            prices(r, b, a, big, stats)
        for ell in range(2, r-3):
            h = (ell+1)*r
            g = Fraction(ell, a)+Fraction(b-ell, big)
            assert Fraction(1, r) < g
            assert Fraction(w-r-h, w)+Fraction(h, w+1)+g < 1
            t = 3*w+3
            assert 3*big <= 2*t-2 and 2*a+1 >= t+ell and 2*big+1 >= t+b
            stats["profiles"] += 1
            stats["seven"] += w >= 7*(r+h)
            calendar(r, ell, False, r <= args.restore, stats)
            if ell >= 5:
                calendar(r, ell, True, r <= args.restore, stats)
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
