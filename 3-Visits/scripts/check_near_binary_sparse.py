"""Three visits for g, 2g+c, and one arbitrary deadline at the sparse endpoints."""

from check_sparse_harmonic_pumping import seed_word
from check_two_exceptional_tasks import construct as two_exceptions
from check_upper_deadline import two_period_word
from second_minimum import construct_second_minimum
from verify_theorems import verify_schedule


def two_short(g, c, n, e):
    d = 2*g+c
    residual = 2*(g-2)-n
    if c == -1 and residual == 1:
        return two_period_word([g]*2+[d]*n) + [n+2]*3
    if c == 1:
        if residual == 0:
            visits = ((1, 2, 3), (4, g+2, 2*g+2), (2*g+3, 2*g+4, 2*g+5))
        elif residual == 1:
            visits = ((1, 2, 3), (4, g+3, 2*g+3), (g, 2*g+2, 2*g+4))
        else:
            visits = ((2, g+2, 2*g+2), (4, g+3, 2*g+3), (1, 3, 5))
    elif residual == 2:
        visits = ((1, 2, 3), (g, 2*g, 2*g+1), (g+1, 2*g+2, 3*g-1))
    else:
        assert residual >= 3
        visits = ((1, g+1, 2*g+1), (g, 2*g, 2*g+2), (2, 3, 4))
    events = [(day, t) for t, triple in zip((0, 1, n+2), visits) for day in triple]
    occupied = {(day-1) % d for day, _ in events}
    phases = [p for p in range(d) if p not in occupied][:n]
    assert len(phases) == n
    events.extend((p+1+i*d, t) for t, p in enumerate(phases, 2) for i in range(3))
    assert len({day for day, _ in events}) == len(events)
    return [t for day, t in sorted(events)]


def construct(g, c, m, n, e):
    """Return IDs indexing [g]*m + [2*g+c]*n + [e]."""
    if g < 1 or c not in (-1, 1) or min(m, n) < 0 or e < 1:
        raise ValueError("invalid parameters")
    d = 2*g+c
    if e*(g*d-m*d-n*g) < g*d:
        raise ValueError("density exceeds one")
    ds = [g]*m + [d]*n + [e]
    if g <= 5:
        word = seed_word(ds)
        if word is None:
            raise ValueError("small-scale witness missing")
        return word
    if not m or not n:
        return two_period_word(ds)
    x = m+n
    if min(m, n) == 1:
        if m == 1:
            ordinary, rare = list(range(1, m+n)), [0, x]
        else:
            ordinary, rare = list(range(m)), [m, x]
        rare.sort(key=ds.__getitem__)
        order = rare + ordinary
        word = two_exceptions(ds[ordinary[0]], len(ordinary), ds[rare[0]], ds[rare[1]])
        return [order[t] for t in word]
    if m == 2:
        return two_short(g, c, n, e)
    r = g-m
    if r > 2:
        raise ValueError("outside sparse endpoint theorem")
    if n == 2*r:
        return two_period_word(ds[:-1]) + [x]*3
    if n == 2:
        return construct_second_minimum(ds)
    assert (r, n) == (2, 3)
    if c == 1:
        u, v, last = [m, m+1], [m+2, x], [m, m+1]
    else:
        u, v, last = [x, m], [m+1, m+2], [m, x]

    def row(pair):
        return [0, 1] + pair + list(range(2, m))
    return row(u) + row(v) + row(last) + v + last + v


def check():
    counts = [0, 0]
    for g in (*range(1, 31), 70, 157):
        for c in (-1, 1):
            d = 2*g+c
            for m in range(g):
                for n in range(d):
                    if g > 5 and min(m, n) > 1 and m > 2 and g-m > 2:
                        continue
                    room = g*d-m*d-n*g
                    if room <= 0:
                        continue
                    e = (g*d+room-1)//room
                    ds = [g]*m+[d]*n+[e]
                    verify_schedule(3, ds, construct(g, c, m, n, e))
                    counts[g > 5] += 1
    print(f"Verified {counts[0]} finite small-scale and {counts[1]} larger endpoint profiles.")


if __name__ == "__main__":
    check()
