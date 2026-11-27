"""Sparse ordinary counts in 3-Visits at deadlines 2g, 3g-1, and one arbitrary e."""

from bisect import bisect_right
from collections import Counter

from check_prefix_subtrees import valid
from check_sparse_harmonic_pumping import seed_word
from check_upper_deadline import two_period_word
from verify_theorems import verify_schedule


# Small-calendar widths for each congruence-admissible ray (side, z, R).
WIDTHS = {
    "a": {2: {6: 8, 8: 7}, 3: {3: 10, 5: 9, 7: 8},
          4: {4: 9, 6: 9, 8: 12}, 5: {3: 16, 5: 12, 7: 11}},
    "b": {2: {2: 6, 5: 5, 8: 4}, 3: {3: 7, 6: 5},
          4: {1: 7, 4: 7, 7: 5}, 5: {2: 8, 5: 7, 8: 6}},
}


def ceildiv(x, y):
    return (x+y-1)//y


def find_word(ds):
    order = sorted(range(len(ds)), key=ds.__getitem__)
    for prefix in {0, 1, len(ds)-max(Counter(ds).values())}:
        head, tail = order[:prefix], order[prefix:]
        clock = two_period_word([ds[t] for t in tail])
        word = [t for t in head for _ in range(3)] + [tail[t] for t in clock]
        if valid(ds, word):
            return word
    return seed_word(ds)


def record(word, ordinary, z):
    visits = [[] for _ in range(z+1)]
    for day, label in enumerate(word, 1):
        if label >= ordinary:
            visits[label-ordinary].append(day)
    return visits


def check_calendar(visits, d, m, f, e):
    """Check exceptional gaps, then the exact homogeneous rank on their complement."""
    occupied = sorted(t for triple in visits for t in triple)
    assert len(set(occupied)) == len(occupied)
    for triple, limit in zip(visits, [f]*(len(visits)-1)+[e]):
        a, b, c = triple
        assert 1 <= a < b < c and max(a, b-a, c-b) <= limit
    assert 3*d - bisect_right(occupied, 3*d) >= 3*m

    def window(start):
        return d - bisect_right(occupied, start+d) + bisect_right(occupied, start)

    cuts = {0, d}
    for t in occupied:
        cuts.update(j for j in (t-2*d, t-d, t) if 0 <= j <= d)
    first, running = window(0), d
    for j in sorted(cuts):
        running = min(running, window(d+j))
        assert first + 2*window(j) >= 3*m
        assert first + window(j) + running >= 3*m


def cutoff(side, z, r_total):
    if side == "a" and r_total <= 2:
        return (1 if r_total == 1 else 2)*z
    h = WIDTHS[side][z][r_total]
    if side == "a":
        s = r_total-2
        r = (3*z+s)//2
        f, e = 2*h//3, ceildiv(2*h, s)-1
        start = max(ceildiv(h+1, 3), ceildiv(z*e, 2*h-s*e))
    else:
        r = (2*z+r_total)//3
        f, e = ceildiv(3*h, 2)-1, 3*h//r_total
        start = h
    ds = [h]*(h-r) + [f]*z + [e]
    word = find_word(ds)
    assert word is not None
    verify_schedule(3, ds, word)
    return start


def lift(visits, old, new, f, e):
    for phase in range(old):
        scaled = [[(new*t+phase)//old for t in triple] for triple in visits]
        for (x, y, z), limit in zip(scaled, [f]*(len(visits)-1)+[e]):
            if max(x, y-x, z-y) > limit:
                break
        else:
            return phase, scaled
    return None


def expand_calendar(events, old, new, old_count, phase):
    """Embed every old event and use the free residues for new majority labels."""
    def embed(t):
        return (new*t+phase)//old
    added = new-old
    expanded = [(embed(t), label if label < old_count else label+added)
                for t, label in events]
    reserved = {embed(i) for i in range(1,old+1)}
    free = [i for i in range(1,new+1) if i not in reserved]
    assert len(free) == added
    for i, day in enumerate(free,old_count):
        expanded.extend((day+turn*new,i) for turn in range(3))
    assert len({t for t, _ in expanded}) == len(expanded)
    return sorted(expanded)


def check():
    outcomes = Counter()
    actual = set()
    for side in ("a", "b"):
        for z in range(2, 6):
            for r_total in range(1, 9):
                if side == "a" and (3*z+r_total)%2 or side == "b" and (2*z+r_total)%3:
                    continue
                if (side, z, r_total) == ("a", 2, 4):
                    continue  # Explicit word in the proof.
                start = cutoff(side, z, r_total)
                history = []
                for g in range(1, start):
                    if side == "a":
                        a, b = z, (6*g-r_total-3*z)//2
                        d, m, f = 3*g-1, b, 2*g
                    else:
                        a, b = (6*g-r_total-2*z)//3, z
                        d, m, f = 2*g, a, 3*g-1
                    room = g*(r_total-2)+a
                    if min(a, b) < 2 or room <= 0:
                        continue
                    e = ceildiv(2*g*(3*g-1), room)
                    actual.add((g, a, b))
                    if e > 3*(a+b):
                        ds = [d]*m + [f]*z
                        word = two_period_word(ds) + [m+z]*3
                        verify_schedule(3, ds+[e], word)
                        outcomes["appended"] += 1
                        continue
                    visits = None
                    for old, candidate, prior in reversed(history[-4:]):
                        lifted = lift(candidate, old, d, f, e)
                        if lifted is not None:
                            phase, visits = lifted
                            events = expand_calendar(prior, old, d, m-(d-old), phase)
                            outcomes["expanded"] += 1
                            break
                    if visits is None:
                        ds = [d]*m + [f]*z + [e]
                        word = find_word(ds)
                        assert word is not None, (g, a, b, e)
                        verify_schedule(3, ds, word)
                        visits = record(word, m, z)
                        events = list(enumerate(word,1))
                        outcomes["seed"] += 1
                    check_calendar(visits, d, m, f, e)
                    verify_schedule(3, [d]*m+[f]*z+[e], [t for _,t in events])
                    history.append((d, visits, events))
    print(f"Verified {sum(len(row) for side in WIDTHS.values() for row in side.values())}"
          f" infinite-ray templates and {len(actual)} distinct finite profiles "
          f"({sum(outcomes.values())} ray cases: {dict(outcomes)}).")


if __name__ == "__main__":
    check()
