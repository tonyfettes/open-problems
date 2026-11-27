"""Verify the residual bases for all deadlines in {g, 2g, ..., Pg} at density <= 1."""

import argparse
from array import array
from itertools import product
from math import factorial, lcm
from random import Random

from check_prefix_subtrees import valid
from check_sparse_harmonic_pumping import seed_word
from check_upper_deadline import two_period_word
from verify_theorems import verify_schedule


def harder_index(counts, weights, strides, room, index):
    """Add one label or tighten one period while keeping the current base width."""
    for i, count in enumerate(counts):
        if count == i:  # At multiplier i+1, the largest possible remainder is i.
            continue
        if weights[i] <= room:
            return index + strides[i]
        for j in range(i+1, len(counts)):
            if counts[j] and weights[i] - weights[j] <= room:
                return index + strides[i] - strides[j]
    return index


def checked_seed(deadlines):
    word = two_period_word(deadlines)
    if valid(deadlines, word):
        return word, True
    word = seed_word(deadlines)
    if word is None:
        raise ValueError(f"missing witness for {deadlines}")
    verify_schedule(3, deadlines, word)
    return word, False


def lift(g, counts, residual_word):
    """Return a full word in sorted multiplier order, using each removed lane once."""
    quotients = [c//p for p, c in enumerate(counts, 1)]
    remainders = [c%p for p, c in enumerate(counts, 1)]
    common = lcm(*range(1, len(counts)+1))
    weight = sum(c*(common//p) for p, c in enumerate(remainders, 1))
    h = (weight+common-1)//common
    free_start = sum(quotients)
    if free_start+h > g:
        raise ValueError("density exceeds one")

    events = []
    residual_ids = []
    lane = label = 0
    for p, (q, r) in enumerate(zip(quotients, remainders), 1):
        for _ in range(q):
            lane += 1
            events.extend((lane+t*g, label+t%p) for t in range(3*p))
            label += p
        residual_ids.extend(range(label, label+r))
        label += r
    for i, t in enumerate(residual_word):
        row, col = divmod(i, h)
        events.append((row*g+free_start+col+1, residual_ids[t]))
    assert len({day for day, _ in events}) == len(events)
    return [t for day, t in sorted(events)]


def check(max_multiplier):
    if max_multiplier < 1:
        raise ValueError("expected a positive maximum multiplier")
    factors = list(range(1, max_multiplier+1))
    common = lcm(*factors)
    weights = [common//p for p in factors]
    strides = [factorial(max_multiplier)//factorial(p) for p in factors]
    total = factorial(max_multiplier)
    # Descending mixed-radix order visits every harder_index before its source.
    roots = array("I", [0])*total
    words = {}
    clocks = lifted = 0
    rng = Random(273)
    for i, counts in enumerate(product(*(range(p-1, -1, -1) for p in factors))):
        index = total-1-i
        weight = sum(c*w for c, w in zip(counts, weights))
        h = (weight+common-1)//common
        harder = harder_index(counts, weights, strides, h*common-weight, index)
        ds = [p*h for p, c in zip(factors, counts) for _ in range(c)]
        if harder == index:
            roots[index] = index
            if ds:
                word, clock = checked_seed(ds)
                clocks += clock
            else:
                word = []
            words[index] = word
        else:
            assert index < harder < total
            root = roots[harder]
            roots[index] = root
            # In sorted order the first len(ds) labels at the root have
            # deadlines <= ds componentwise. Discard any remaining labels.
            word = [t for t in words[root] if t < len(ds)]
        verify_schedule(3, ds, word)

        if index == 0 or index % 4093 == 0:
            extra = [rng.randrange(4) for p in factors]
            g = max(1, h+sum(extra)+rng.randrange(3))
            full = [c+p*q for c, p, q in zip(counts, factors, extra)]
            full_ds = [p*g for p, c in zip(factors, full) for _ in range(c)]
            verify_schedule(3, full_ds, lift(g, full, word))
            lifted += 1
    print(f"P={max_multiplier}: {total:,} residual words verified, including the empty word; "
          f"{len(words)-1:,} nonempty maximal profiles ({clocks:,} initial clocks).")
    print(f"Verified {lifted} full lane expansions.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("max_multiplier", type=int, nargs="?", default=9)
    check(parser.parse_args().max_multiplier)
