"""Construct three-visit schedules for all deadlines within one day of g and 2g."""

from itertools import chain, islice
from math import lcm

from check_binary_harmonic_exact import word as balanced_word
from check_harmonic_perturbations import verify
from check_one_long import one_long_word
from check_upper_deadline import construct as upper_deadline_word
from verify_theorems import construct_3visits_dmin_n_minus_1


def uniform_phases(period, short, long):
    """Give each short a fixed phase modulo period, each long one modulo 2*period."""
    m = len(short)
    slots = chain(range(m + 1, period + 1), range(period + m + 1, 2 * period + 1))
    events = [(i + k * period, task) for i, task in enumerate(short, 1) for k in range(3)]
    for phase, task in zip(islice(slots, len(long)), long, strict=True):
        events.extend((phase + 2 * k * period, task) for k in range(3))
    return [task for _, task in sorted(events)]


def finish(first, middle, third, early, late):
    """A middle-row early ID or None marks a position for a late task."""
    early_ids = set(early)
    late_it = iter(late)
    middle = [next(late_it) if task is None or task in early_ids else task for task in middle]
    assert next(late_it, None) is None
    early_order = [task for task in third if task in early_ids]
    return first + middle + third + late + early_order + late


def lower_critical(h, ds, short, long):
    # Here R=2h+1=2g-1 and long tasks have deadlines at least R.
    m = len(short)
    r = h - m
    long = sorted(long, key=ds.__getitem__, reverse=True)
    early, late = long[:r], long[r:]
    relaxed = next((task for task in short if ds[task] > h), None)
    if relaxed is not None:
        if m == 1:
            return uniform_phases(h + 1, short, long)
        a = next(task for task in short if task != relaxed)
        rest = [task for task in short if task not in (a, relaxed)]
        first = [a, a] + rest + early
        middle = [relaxed, a] + rest + early + [None]
        third = [relaxed] + rest + [relaxed] + early
    else:
        first, third = [], []
        used = 0
        for x in early:
            block = short[used:used + ds[x] - (2 * h + 1)]
            used += len(block)
            first.extend([x, *block])
            third.extend([*block, x])
        assert used == m
        middle = first + [None]
    return finish(first, middle, third, early, late)


def split_long(ds, long, r, target, guards):
    """Minimize early two-day deficits while protecting the end of the middle row."""
    by_deficit = sorted(long, key=lambda task: target - ds[task])
    reserved = []
    for limit in ((0, 1) if guards == 0 else (1,) if guards == 1 else ()):
        if not by_deficit or target - ds[by_deficit[0]] > limit:
            return None
        reserved.append(by_deficit.pop(0))
    early = by_deficit[:r]
    late = by_deficit[r:] + reserved
    late.sort(key=ds.__getitem__)
    return early, late


def upper_critical(h, ds, short, long):
    target = 2 * h + 1
    m = len(short)
    r = h - m
    if m == 1:
        return upper_deadline_word(ds)
    if r == 0:
        return one_long_word(ds)
    fast = [i for i in short if ds[i] == h - 1]
    neutral = [i for i in short if ds[i] == h]
    donors = [i for i in short if ds[i] == h + 1]
    if not fast and not neutral and r == 1:
        order = sorted(range(len(ds)), key=ds.__getitem__)
        word = construct_3visits_dmin_n_minus_1([ds[i] for i in order])
        return [order[i] for i in word]

    c = donors.pop()
    if fast:
        a, u = fast.pop(), donors.pop()
        first, middle, third = [a, u, a], [c, a, u], [c, u]
    else:
        a = neutral.pop() if neutral else donors.pop()
        first, middle, third = [a, a], [c, a], [c]
    for f in fast:
        p, q = donors.pop(), donors.pop()
        first.extend([p, q, f])
        middle.extend([p, f, q])
        third.extend([f, p, q])

    for guards in (2, 1, 0):
        split = split_long(ds, long, r, target, guards)
        if split is None:
            continue
        early, late = split
        needed = guards + sum(ds[x] == target - 2 for x in early)
        if needed <= len(donors):
            break
    else:
        raise AssertionError("the density bound guarantees a split")
    tail = [donors.pop() for _ in range(guards)]
    for x in early:
        if ds[x] == target - 2:
            p = donors.pop()
            first.extend([p, x])
            middle.extend([x, p])
            third.extend([x, p])
        else:
            first.append(x)
            middle.append(x)
            third.append(x)
    rest = neutral + donors
    first.extend(rest + tail)
    middle.extend(rest + [None] + tail)
    third.extend(rest + tail + [c])
    return finish(first, middle, third, early, late)


def construct(g, short_ds, long_ds):
    short_ds, long_ds = list(short_ds), list(long_ds)
    ds = short_ds + long_ds
    if (g < 1 or any(d < 1 for d in ds) or any(abs(d - g) > 1 for d in short_ds)
            or any(abs(d - 2 * g) > 1 for d in long_ds)):
        raise ValueError("invalid tier or deadline")
    scale = lcm(*set(ds))
    if sum(scale // d for d in ds) > scale:
        raise ValueError("density exceeds one")
    m = len(short_ds)
    r_total = 2 * m + len(long_ds)
    if r_total == 2 * g:
        return balanced_word(g, short_ds, long_ds)
    if not m or not long_ds:
        if not ds or min(ds) >= len(ds):
            return list(range(len(ds))) * 3
        return upper_deadline_word(ds)
    short, long = list(range(m)), list(range(m, len(ds)))
    if r_total <= 2 * g - 2:
        return uniform_phases(g - 1, short, long)
    if r_total == 2 * g - 1:
        return lower_critical(g - 1, ds, short, long)
    assert r_total == 2 * g + 1
    return upper_critical(g, ds, short, long)


def triples(total):
    return ((a, b, total - a - b) for a in range(total + 1) for b in range(total - a + 1))


def main():
    counts = [0, 0, 0]
    for g in range(2, 13):
        periods = (g - 1, g, g + 1, 2 * g - 1, 2 * g, 2 * g + 1)
        scale = lcm(*periods)
        weights = [scale // d for d in periods]
        for m in range(1, g + 1):
            for size in (2 * g - 2, 2 * g - 1, 2 * g + 1):
                ell = size - 2 * m
                if ell < 1:
                    continue
                for a in triples(m):
                    for b in triples(ell):
                        if sum(x * w for x, w in zip(a + b, weights)) > scale:
                            continue
                        short = [d for d, x in zip(periods[:3], a) for _ in range(x)]
                        long = [d for d, x in zip(periods[3:], b) for _ in range(x)]
                        verify(short + long, construct(g, short, long))
                        counts[(2 * g - 2, 2 * g - 1, 2 * g + 1).index(size)] += 1
    print("Checked R=2g-2, 2g-1, 2g+1:", *counts)


if __name__ == "__main__":
    main()
