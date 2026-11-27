"""Check three rare-label absorption constructions on their actual visit words."""

from fractions import Fraction
from math import ceil
from random import Random

from check_upper_deadline import two_period_word
from verify_theorems import verify_schedule


def reserved_phases(p, q, g, m, n, k, e):
    """The general contaminated-lane construction. Labels index the three groups."""
    if not p or not q or not g or not k or not e:
        raise ValueError("expected positive periods and a nonempty rare class")
    j = (q*g*k + e-1) // e
    if j >= g or n < (q-1)*j or q*m + p*(n+j) > p*q*g:
        raise ValueError("reserved-lane conditions do not hold")
    phases = [(i*q*g + j-1) // j for i in range(1, j+1)]
    dirty = {(day-1) % g for day in phases}
    mask = set(phases)
    reserved = [day for day in range(1, q*g+1) if (day-1) % g in dirty and day not in mask]
    ordinary = [r for r in range(1, g+1) if r-1 not in dirty]
    ds = [p*len(ordinary)]*m + [q*len(ordinary)]*(n-len(reserved))
    events = []
    for i, label in enumerate(two_period_word(ds)):
        block, col = divmod(i, len(ordinary))
        events.append((block*g + ordinary[col], label))
    for i, day in enumerate(reserved, len(ds)):
        events.extend((day+b*q*g, i) for b in range(3))
    for i in range(3*k):
        cycle, col = divmod(i, j)
        events.append((cycle*q*g + phases[col], m+n+i%k))
    assert len({d for d, label in events}) == len(events)
    return [t for day, t in sorted(events)]


def multiple_phases(d, q, m, n, k, e):
    f = q*d
    j = (f*k + e-1) // e
    if j > d-m or q*m+n+j > f:
        raise ValueError("integer-multiple phase conditions do not hold")
    rare = [(i*f+j-1)//j for i in range(1, j+1)]
    dirty = {(day-1) % d for day in rare}
    short = [r for r in range(d) if r not in dirty][:m]
    used, mask = set(short), set(rare)
    long = [r for r in range(1, f+1) if (r-1) % d not in used and r not in mask][:n]
    events = [(r+1+b*d, t) for t, r in enumerate(short) for b in range(3)]
    events += [(r+b*f, m+t) for t, r in enumerate(long) for b in range(3)]
    events += [(i//j*f + rare[i%j], m+n+i%k) for i in range(3*k)]
    assert len({day for day, _ in events}) == len(events)
    return [t for _, t in sorted(events)]


def retirement(d, f, m, n, extra):
    k = len(extra)
    slack = f-n-ceil(Fraction(f*m, d))
    eta = Fraction(max(0, 3*k-slack)*d, m)
    u = 3*d+eta
    if slack < 0 or eta > f or min(extra) < 3*m + min(3*n, u*n//f) + k:
        raise ValueError("retirement conditions do not hold")
    events = [(Fraction(j*d, m), (j-1)%m) for j in range(1, 3*m+1)]
    events += [(Fraction(j*f, n), m+(j-1)%n) for j in range(1, 3*n+1)]
    events.sort()
    block = list(range(m+n, m+n+k))*3
    return [i for t, i in events if t <= u] + block + [i for t, i in events if t > u]


def check():
    rng = Random(193)
    counts = [0]*3
    for _ in range(3000):
        p, q, g = rng.randint(1, 5), rng.randint(1, 5), rng.randint(7, 45)
        m, n, k = rng.randint(1, p*g), rng.randint(1, q*g), rng.randint(1, 8)
        e = rng.randint(k, 8*g)
        try:
            word = reserved_phases(p, q, g, m, n, k, e)
        except ValueError:
            pass
        else:
            verify_schedule(3, [p*g]*m+[q*g]*n+[e]*k, word)
            counts[0] += 1
        try:
            word = multiple_phases(g, q, m, n, k, e)
        except ValueError:
            pass
        else:
            verify_schedule(3, [g]*m+[q*g]*n+[e]*k, word)
            counts[1] += 1
        extra = [rng.randint(3*g, 7*g) for _ in range(k)]
        try:
            word = retirement(g, q*g+1, m, n, extra)
        except ValueError:
            pass
        else:
            verify_schedule(3, [g]*m+[q*g+1]*n+extra, word)
            counts[2] += 1
    assert all(counts)
    print("Verified general phase, integer-multiple phase, and retirement words:", *counts)


if __name__ == "__main__":
    check()
