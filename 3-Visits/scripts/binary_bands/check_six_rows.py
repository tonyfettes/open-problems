#!/usr/bin/env python3
"""Replay the six-row construction with all three types at a cut."""
from fractions import Fraction
from random import Random
from argparse import ArgumentParser
from collections import Counter
from math import ceil, lcm

from check_one_spare_day import verify_schedule


def layout(q, p, h):
    A = sum(x > 0 for x in p[3::3])
    B = sum(x > 0 for x in q[2::2])
    step = [0, max(1, p[2])] + [1] * (A+B+1)
    for i in range(1, A+1):
        step[i+2] = max(1, p[3*i+2])
    for i in range(1, B+1):
        x = q[2*i]
        step[A+i+1] = max(step[A+i+1], x)
        step[A+i+2] = x
    if A:
        step[2] = max(1, p[4], p[3]-step[3])
    step[2] += max(0, p[1]-sum(step))
    w = [0, 1]
    for d in step[1:]:
        w.append(w[-1]+d)
    K = [0]
    for x in h[5::6]:
        if x:
            K.append(K[-1]+x)
    return A, B, w, K


def schedule(g, q, p, h, tail=()):
    D = 6*g
    E = (sum(Fraction(3*x, 2*g-x) for x in q)
         + sum(Fraction(2*x, 3*g-x) for x in p)
         + sum(Fraction(x, D-x) for x in h))
    assert E + sum(Fraction(D, x) for x in tail) <= 1
    assert all(2*x <= g for x in q) and all(x < g for x in p)
    assert all(x < 3*g for x in h)
    f, m, l = len(q)//2, len(p)//3, (len(h)+1)//6
    assert f+m+l == g and f*m*l
    assert len(q) == 2*f and len(p) == 3*m and len(h) == 6*l-1
    A, B, w, K = layout(q, p, h)
    jobs = []
    used = set()

    def add(d, *dates):
        assert len(dates) == 3 and dates == tuple(sorted(dates)), (d, dates)
        prev = 0
        for t in dates:
            assert 0 < t-prev <= d, (d, dates, w, K, A, B, E)
            assert t not in used, (d, dates, t, w, K, A, B, E)
            used.add(t)
            prev = t
        jobs.append((d, dates))

    def job(d, *visits):
        assert all(1 <= x <= g for r, x in visits), (d, visits, w, K, E)
        add(d, *((r-1)*g+x for r, x in visits))

    def fill(except_cols):
        cols = iter(x for x in range(1, g+1) if x not in except_cols)
        for _ in range(f-B-1):
            x = next(cols)
            for r in (1, 2):
                job(2*g, (r,x), (r+2,x), (r+4,x))
        for _ in range(m-A-1):
            x = next(cols)
            for r in (1, 2, 3):
                job(3*g, (r,x), (r+3,x), (r+6,x))
        for x in cols:
            for r in range(1, 7):
                job(D, (r,x), (r+6,x), (r+12,x))

    if not E:
        A = B = -1
        fill({g})
        for r in range(2, 7):
            job(D, (r,g), (r+6,g), (r+12,g))
        # Use the missing row-one date at g for the first tail task.
        if tail:
            add(tail[0], g, D+g, 2*D+g)
        if len(tail)>1:
            add(tail[1], D+1, 2*D+1, 3*D+1)
        mode = 'exact'
    elif any(K[i]+h[6*i+4] == g for i in range(len(K))):
        assert E == 1 and sum(q)+sum(p) == 0
        A = B = -1
        b = h[0]
        v = D//b-1
        for i in range(1, v+1):
            add(D-b, i*b, (v+i)*b, (2*v+i)*b)
        fill(set(range(b, g+1, b)))
        mode = 'cycle'
    else:
        mode = 'normal'
        u0 = w[-1]
        if (w[-2]+h[4] > g
                or any(u0+K[i]+h[6*i+4] > g for i in range(1,len(K)))):
            assert not B
            if A:
                assert A == 1 and sum(q) == 0 and p[:4] == (1,)*4 and sum(p) == 4
                mode = 'four'
                u0 = 3
                w[-1] = next(x for x in range(4,g+1) if x-u0 not in K)
            else:
                assert p[1] <= 1 and q[1] == 0, (q,p,h)
                mode = 'low'
                u0 = 1
                w[2:] = [x for x in range(2,g+1) if x-1 not in K][:2]
            assert E >= Fraction(1,2) or (g==4 and mode=="low" and E == Fraction(11,23)), (E, w, K)
        u = [u0+x for x in K]
        a, b, k, z, v, U = 1, w[2], w[A+1], w[A+2], w[-2], w[-1]
        fill(set(w[1:]) | set(u[1:]))
        # Shortest pair and three middle tasks.
        job(2*g-q[0], (1,a), (1,b), (1,w[3]))
        if mode == 'low':
            job(2*g-q[1], (2,a), (2,b), (2,U))
            job(3*g-p[0], (3,a), (5,a), (6,U))
            job(3*g-p[1], (3,b), (4,U), (7,b))
            job(3*g-p[2], (3,U), (6,b), (8,b))
        else:
            job(2*g-q[1], (2,a), (2,b), (3,U))
            job(3*g-p[0], (3,a), (5,a), (6,U))
            job(3*g-p[1], (2,w[3]), (4,U), (7,a))
            job(3*g-p[2], (3,b), (6,a), (8,k))
        for i in range(1,A+1):
            x,y = 3*i+2,3*i
            if mode == 'four':
                x,y = y,x
            job(3*g-p[x], (1,w[i+3]), (4,w[i+2]), (7,w[i+1]))
            job(3*g-p[y], (2,w[i+3]), (5,w[i+1]), (8,w[i]))
            job(3*g-p[3*i+1], (3,w[i+2]), (6,w[i+1]), (9,w[i]))
        for i in range(1,B+1):
            j = A+i
            for r in (1,2):
                job(2*g-q[2*i+r-1], (r,w[j+3]), (r+2,w[j+2]), (r+4,w[j+1]))
        # Five exceptional long tasks.
        if mode == 'low':
            entries = [
                ((4,a), (7,U), (10,U)),
                ((4,b), (8,U), (11,U)),
                ((5,b), (9,b), (13,b)),
                ((5,U), (9,U), (13,U)),
                ((6,a), (10,b), (14,U)),
            ]
            third = [(11,b), (12,b)] + [(r,b) for r in range(14,18)]
            pairs = [(12,U)]
            if E < Fraction(1,2):
                entries[-1] = ((6,a), (11,b), (14,U))
                third = [(12,b), (12,U), (14,b), (15,b), (16,U), (17,b)]
                pairs = [(10,b)]
        elif E >= Fraction(1,2):
            if mode == 'four':
                z = U
            entries = [
                ((4,a), (7,z), (10,z)),
                ((4,b), (8,z), (11,z)),
                ((5,v), (9,k), (12,z)),
                ((5,U), (9,z), (13,a)),
                ((6,v), (11,a), (14,z)),
            ]
            third = [(10,a), (13,z)] + [(r,a) for r in range(14,18)]
            pairs = [(12,a)]
        elif E <= Fraction(1,3):
            entries = [
                ((4,a), (8,z), (11,z)),
                ((4,b), (9,k), (12,z)),
                ((5,v), (9,z), (14,z)),
                ((5,U), (10,a), (15,z)),
                ((6,v), (11,a), (16,z)),
            ]
            third = [(10,z)] + [(r,a) for r in range(13,18)]
            pairs = [(7,z), (12,a)]
        else:
            entries = [
                ((4,a), (7,z), (11,z)),
                ((4,b), (8,z), (12,z)),
                ((5,v), (9,k), (13,z)),
                ((5,U), (10,a), (14,z)),
                ((6,v), (11,a), (16,z)),
            ]
            third = [(10,z)] + [(r,a) for r in range(13,18)]
            pairs = [(9,z), (12,a)]
        for x,times in zip(h, entries):
            job(D-x, *times)
        for i in range(1,len(u)):
            for r in range(1,7):
                last = third[r-1] if i == 1 else (r+12, u[i-2])
                job(D-h[6*i+r-2], (r,u[i]), (r+6,u[i-1]), last)
        for j,(r,x) in enumerate(pairs[:len(tail)],1):
            t = (r-1)*g+x
            add(tail[j-1], t, t+D, 3*D+j)

    # Compact the partial calendar and append all remaining tasks.
    got = sorted(d for d, _ in jobs)
    target = ([2*g-x for x in q] + [3*g-x for x in p] + [D-x for x in h])
    done = len(got)-len(target)
    assert done >= 0 and got == target+list(tail[:done])
    assert len(used) == 3*len(jobs)
    dates = [(t, i) for i, (_, triple) in enumerate(sorted(jobs)) for t in triple]
    word = [i for _, i in sorted(dates)]
    for i in range(done, len(tail)):
        word.extend([len(target)+i]*3)
    verify_schedule(3, target+list(tail), word)
    return mode


def profiles(g):
    """Enumerate all cores of width g by integer excess."""
    D = 6*g
    unit = lcm(*range(1, D+1))
    costs = {}
    for k, limit in ((3, g//2), (2, g-1), (1, 3*g-1)):
        costs[k] = [unit*k*x//(D//k-x) for x in range(limit+1)]

    def group(k, n, room, bound=None):
        if not n:
            yield (), room
            return
        yield (0,)*n, room
        if bound is None:
            bound = len(costs[k])-1
        for x in range(1, bound+1):
            cost = costs[k][x]
            if cost > room:
                break
            for rest, left in group(k, n-1, room-cost, x):
                yield (x,)+rest, left

    for f in range(1, g-1):
        for m in range(1, g-f):
            for q, first in group(3, 2*f, unit):
                for p, second in group(2, 3*m, first):
                    for h, last in group(1, 6*(g-f-m)-1, second):
                        yield q, p, h, Fraction(last, unit)


def sample(rng, g):
    """Use a random order and spend the remaining excess on individual labels."""
    f, end = sorted(rng.sample(range(1, g), 2))
    labels = [[], [0]*(6*(g-end)-1), [0]*(3*(end-f)), [0]*(2*f)]
    room = Fraction(1)
    indices = [(k, i) for k in (1, 2, 3) for i in range(len(labels[k]))]
    rng.shuffle(indices)
    for k, i in indices[:rng.randint(1, len(indices))]:
        a = 6*g//k
        limit = min((0, 3*g-1, g-1, g//2)[k], int(a*room/(k+room)))
        if limit:
            x = rng.choice((1, rng.randint(0, limit), rng.randint(0, limit)))
            room -= Fraction(k*x, a-x)
            labels[k][i] = x
    return (*(tuple(sorted(t, reverse=True)) for t in labels[:0:-1]), room)


def test(g, q, p, h, room, stats, count):
    length = count if room else 0
    tail = (max(6*g+1, ceil(6*g*length/room)),)*length if length else ()
    try:
        mode = schedule(g, q, p, h, tail)
    except Exception:
        print("failed", g, q, p, h, tail)
        raise
    stats[mode] += 1
    stats["cores"] += 1
    stats["no excess left"] += not room
    stats["tails"] += bool(tail)
    stats["including tail at density one"] += room == sum(Fraction(6*g,d) for d in tail)
    stats["four or more classes in core"] += sum(len(set(t)) for t in (q,p,h)) >= 4
    stats["all groups moving"] += q[2:3] > (0,) and p[3:4] > (0,) and h[5:6] > (0,)


def main():
    parser = ArgumentParser()
    parser.add_argument("--width", type=int, default=5)
    parser.add_argument("--trials", type=int, default=1000)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("run without -O")
    stats = Counter()
    for g in range(3, args.width+1):
        for j, item in enumerate(profiles(g)):
            test(g, *item, stats, (1, 2, 3, 7)[j % 4])
        print("through width", g, dict(stats), flush=True)
    rng = Random(63021)
    stats = Counter()
    for _ in range(args.trials):
        g = rng.randint(3, 150)
        test(g, *sample(rng, g), stats, rng.randint(1, 10))
    print("random", dict(stats))


if __name__ == "__main__":
    main()
