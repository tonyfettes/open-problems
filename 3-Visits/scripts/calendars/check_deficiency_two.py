"""Finite certificates for two unoccupied columns and arbitrary further jobs."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import ceil, lcm

from check_prefix_subtrees import upper, valid
from check_sparse_harmonic_pumping import seed_word
from verify_theorems import verify_schedule


def quick_word(ds):
    """Only accepted words are used as certificates; a failed search permits branching."""
    ids = sorted(range(len(ds)), key=ds.__getitem__)
    for head in range(len(ds) + 1):
        word = [i for i in ids[:head] for _ in range(3)] + ids[head:] * 3
        if valid(ds, word):
            return word
    return seed_word(ds, repair=False)


def replay(ds):
    word = quick_word(ds) or seed_word(ds)
    assert word is not None, ds
    verify_schedule(3, ds, word)


def minimal_profiles(k):
    # Exact strict test sum(8/(b_i+1)) < 2, with integer arithmetic.
    unit = lcm(*range(5, 34))
    weights = {b: 8 * unit // (b + 1) for b in range(3, 33)}
    for profile in combinations_with_replacement(range(4, 33), k):
        cost = sum(weights[b] for b in profile)
        if cost >= 2 * unit:
            continue
        # One may lower only the first occurrence of a value.
        if any(b > 4 and (i == 0 or b > profile[i-1])
               and cost + weights[b-1] - weights[b] < 2 * unit
               for i, b in enumerate(profile)):
            continue
        yield profile


def check_seeds():
    counts = []
    for k in (4, 5, 6):
        count = 0
        for profile in minimal_profiles(k):
            count += 1
            if k == 4 and profile[0] >= 15:
                assert profile == (15, 15, 15, 16)
            else:
                replay([8] * 6 + list(profile))
        counts.append(count)
    assert counts == [232, 1037, 2142]
    return counts


def check_many():
    count = 0
    for d in range(9, 25):
        m = d - 2
        for k in range(7, 7 + 18 // (d - 6)):
            cap = 3 * (m + k) - 3
            lower = [ceil(Fraction(i * d * cap, 2 * cap - (k - i) * d))
                     for i in range(1, k + 1)]
            replay([d] * m + lower)
            count += 1
    return count


def check_small(d, deficiency=2):
    m = d - deficiency
    guarantee = Fraction(5, 6)
    nodes = 0
    closed = 0

    def new_cut(k):
        return 3 * (m + k) - 1, guarantee

    def visit(extra, room, cuts):
        nonlocal nodes, closed
        nodes += 1
        k = len(extra)
        cap = min(upper(shift, 1, margin, room) for shift, margin in cuts if margin > room)
        low = extra[-1] if extra else 1
        max_k, remaining, limit = k, room, cap
        while limit >= low and remaining * limit >= 1:
            max_k += 1
            remaining -= Fraction(1, limit)
            shift, margin = new_cut(max_k)
            limit = upper(shift, 1, margin, remaining)
        proxy = extra + tuple(max(low, ceil(j / room)) for j in range(1, max_k - k + 1))
        ds = [d] * m + list(proxy)
        word = quick_word(ds)
        if word is not None:
            verify_schedule(3, ds, word)
            closed += 1
            return
        replay([d] * m + list(extra))
        if not room:
            return
        for e in range(max(low, ceil(1 / room)), cap + 1):
            kept = [(shift, margin - Fraction(1, e - shift))
                    for shift, margin in cuts if e > shift]
            kept.append(new_cut(k + 1))
            visit(extra + (e,), room - Fraction(1, e), kept)

    visit((), Fraction(deficiency, d), [new_cut(0)])
    return nodes, closed


if __name__ == "__main__":
    small = [check_small(d) for d in range(5, 9)]
    assert small == [(257, 214), (522, 427), (1159, 845), (2026, 1437)]
    many = check_many()
    assert many == 31
    print(f"Checked small prefix trees {small}, {many} high-count envelopes,",
          f"and {check_seeds()} scale-free minimal profiles.")
