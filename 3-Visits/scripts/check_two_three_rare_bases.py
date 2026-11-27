"""Produce and independently verify the finite 2g:3g bases for k equal rogue labels."""

import argparse
from collections import Counter
from random import Random

from check_prefix_subtrees import valid
from check_sparse_harmonic_pumping import seed_word
from check_two_three_exchange import reserved_phases
from check_upper_deadline import two_period_word
from second_minimum import construct_second_minimum
from verify_theorems import verify_schedule


def direct(g, a, b, k, e, ds):
    if not a or not b:
        return two_period_word(ds)
    if min(ds) >= len(ds):
        return list(range(len(ds))) * 3
    if sorted(ds)[1] >= len(ds)-1:
        return construct_second_minimum(ds)
    # Finish the rare class first when the two tightened bulk deadlines suffice.
    d, f = 2*g-3*k, 3*g-3*k
    if d > 0 and a*f + b*d <= d*f:
        return list(range(a+b, a+b+k))*3 + two_period_word([d]*a+[f]*b)
    for p, q, m, n in ((2, 3, a, b), (3, 2, b, a)):
        try:
            word = reserved_phases(p, q, g, m, n, k, e)
        except ValueError:
            continue
        if p == 3:
            word = [a+t if t < b else t-b if t < a+b else t for t in word]
        return word
    word = two_period_word(ds)
    if valid(ds, word):
        return word
    return None


def expand(previous, g, a, b, k, e):
    """Embed a smaller word into evenly spaced columns if its actual rare gaps fit."""
    old_g, old_a, old_b, old_word = previous
    old_bulk = old_a + old_b
    intervals = []
    last = [0]*k
    for day, t in enumerate(old_word, 1):
        if t >= old_bulk:
            i = t-old_bulk
            intervals.append((last[i], day))
            last[i] = day
    for phase in range(old_g):
        def embed(t):
            return (t*g+phase)//old_g
        if all(embed(v)-embed(u) <= e for u, v in intervals):
            break
    else:
        return None

    def label(t):
        if t < old_a:
            return t
        if t < old_bulk:
            return a + t - old_a
        return a + b + t - old_bulk

    events = [(embed(day), label(t)) for day, t in enumerate(old_word, 1)]
    occupied = {embed(col) for col in range(1, old_g+1)}
    next_short, next_long = old_a, old_b
    for col in range(1, g+1):
        if col in occupied:
            continue
        if next_short < a:
            events.extend((col+j*g, next_short+j%2) for j in range(6))
            next_short += 2
        else:
            events.extend((col+j*g, a+next_long+j%3) for j in range(9))
            next_long += 3
    assert (next_short, next_long) == (a, b)
    assert len({day for day, _ in events}) == len(events)
    return [t for day, t in sorted(events)]


def check(k):
    methods = Counter()
    for residual in range(1, 9*k):
        known = []
        for g in range(1, residual+1):
            e = (6*g*k+residual-1)//residual
            current = []
            for a in range((6*g-residual)//3+1):
                twice_b = 6*g-residual-3*a
                if twice_b % 2:
                    continue
                b = twice_b//2
                ds = [2*g]*a + [3*g]*b + [e]*k
                method = "direct"
                word = direct(g, a, b, k, e, ds)
                if word is None:
                    method = "expanded"
                    for source in reversed(known):
                        _, old_a, old_b, _ = source
                        if (a >= old_a and b >= old_b
                                and (a-old_a) % 2 == 0 and (b-old_b) % 3 == 0):
                            word = expand(source, g, a, b, k, e)
                            if word is not None:
                                break
                if word is None:
                    method = "seed"
                    word = seed_word(ds)
                if word is None:
                    # A different label order changes ties in the seed search.
                    order = list(range(len(ds)))
                    Random(214).shuffle(order)
                    candidate = seed_word([ds[i] for i in order])
                    if candidate is not None:
                        word = [order[i] for i in candidate]
                if word is None:
                    raise ValueError(f"missing witness for k={k}, g={g}, a={a}, b={b}, e={e}")
                verify_schedule(3, ds, word)
                methods[method] += 1
                current.append((g, a, b, word))
            known.extend(current)
    print(f"k={k}: {sum(methods.values())} verified profiles "
          f"({methods['direct']} direct, {methods['expanded']} expanded, {methods['seed']} seeds).",
          flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs="*", type=int, default=[2, 3, 4, 5, 6])
    args = parser.parse_args()
    for count in args.counts:
        check(count)
