"""Explicit schedules for two populated deadline bands near the ratio 1:2."""
from math import lcm
from random import Random

from check_binary_mixed_packets import take
from check_binary_rank_sweep import packet_rows
from verify_theorems import verify_schedule


def fill_middle(middle, y, m, danger, safe):
    reserved = {j for j, pos in enumerate((i for i, t in enumerate(middle, 1)
                                           if t >= m)) if danger(j + 1, pos)}
    protected = [i for i in y if safe(i)]
    special = iter(take(protected, len(reserved)))
    other = iter([i for i in y if not safe(i)] + protected)
    in_order = [next(special) if j in reserved else next(other) for j in range(len(y))]
    by_slot = iter(in_order)
    return [next(by_slot) if t >= m else t for t in middle], in_order


def short_frame(ds, m, h, odd, a, c, front, tail):
    removed = {a, c, *front, *tail}
    ysize = h - m + odd
    longs = sorted(range(m, len(ds)), key=ds.__getitem__)
    y, x = longs[:ysize], longs[ysize:]
    first, mid, third = packet_rows({i: ds[i] - h for i in range(m) if i not in removed},
                                    {i: ds[i] - (2 * h + odd - 1) for i in x})
    first, third = front + first + tail, front + third + tail
    # An unmatched hole, when present, stands just before the high-deadline tail.
    mid = front + mid + [len(ds)] * odd + tail
    mid, y = fill_middle(mid, y, m, lambda j, pos: False, lambda i: True)
    x = [i for i in third if i >= m]
    return [a, a] + first + [c, a] + mid + [c] + third + [c] + y + x + y


def protect_middle(ds, x, y, horizon, need):
    missing = max(0, need - sum(ds[i] >= horizon for i in y))
    eligible = [j for j, i in enumerate(x) if ds[i] >= horizon]
    receivers = [j for j, i in enumerate(y) if ds[i] < horizon]
    if missing > min(len(eligible), len(receivers)):
        raise ValueError("not enough long deadlines for the boundary positions")
    # x and y are sorted. Use the smallest eligible donors and the largest receivers.
    if missing:
        dispersion = sum(ds[i] for i in x) - sum(ds[i] for i in y)
        cost = 0
        for j, z in zip(eligible[:missing], receivers[-missing:]):
            cost += ds[x[j]] - ds[y[z]]
            x[j], y[z] = y[z], x[j]
        if min(len(eligible), len(receivers)) >= 4 * missing:
            assert 4 * cost <= dispersion


def long_frame(ds, m, h, odd, width, guard):
    horizon = 2 * h + odd
    t = 2 - odd
    longs = sorted(range(m, len(ds)), key=ds.__getitem__)
    delayed = longs[-t:]
    regular = longs[:-t]
    if any(ds[i] < horizon + 1 - t + j for j, i in enumerate(delayed, 1)):
        raise ValueError("no long tasks can take the delayed first visits")
    half = len(regular) // 2
    y, x = regular[:half], regular[half:]
    # The first G ordinary shorts determine how many early virtual slots need protection.
    by_period = sorted(range(m), key=ds.__getitem__)
    a = by_period[0]
    prefix = by_period[-guard:]
    if a in prefix:
        raise ValueError("too few short tasks for the prefix")
    k = max(0, h - min(ds[i] for i in prefix))
    need = min(half, (2 * k + 2) * guard)
    protect_middle(ds, x, y, horizon, need)
    base_period = 2 * h - t
    available = sorted((i for i in x if ds[i] > base_period), key=ds.__getitem__, reverse=True)
    tail = take(available, guard)
    heads = ([], [], [])
    removed = {a, *prefix, *tail}
    if k:
        offset = 0
        charge = 0
        while offset < guard:
            donors = take(available, 2 * k)
            cap = min(ds[i] for i in donors) - base_period
            batch = prefix[offset:offset + cap]
            offset += len(batch)
            charge += sum(ds[i] - base_period for i in donors)
            removed.update(donors)
            blocks = (donors + batch, donors[:k] + batch + donors[k:], batch + donors)
            for row, block in zip(heads, blocks):
                row.extend(block)
        assert charge <= 2 * k * guard + 4 * k * (width + 2)
    else:
        for row in heads:
            row.extend(prefix)
    assert len(heads[0]) + len(tail) <= (2 * k + 2) * guard
    core = packet_rows({i: ds[i] - h for i in range(m) if i not in removed},
                       {i: ds[i] - (2 * h - t) for i in x if i not in removed})
    first, mid, third = [head + row + tail for head, row in zip(heads, core)]
    base = h - t
    def needs_protection(j, pos):
        return max(3 + base + pos, 2 * h - t + j - pos) > 2 * h - width
    mid, y = fill_middle(mid, y, m, needs_protection, lambda i: ds[i] >= horizon)
    x = [i for i in third if i >= m]
    return [a] * 3 + first + mid + delayed + third + y + delayed * 2 + x + y


def construct(short, long, *, require_bound=True):
    """Return task IDs with shorts numbered first. Below the bound, try the same layouts."""
    ds = list(short) + list(long)
    m = len(short)
    r, odd = divmod(len(long), 2)
    h = m + r
    if not m or not r or min(ds) <= 0:
        raise ValueError("expected two populated groups of positive deadlines")
    width = max(1, max(abs(d - h) for d in short), max(abs(d - 2 * h) for d in long))
    scale = lcm(*set(ds))
    if sum(scale // d for d in ds) > scale:
        raise ValueError("density exceeds one")
    if require_bound and min(m, r) < 85 * (width + 3)**2:
        raise ValueError("group sizes below the uniform theorem bound")
    guard = width + 3
    if not odd and all(d == h for d in short) and all(d == 2 * h for d in long):
        s, x, y = list(range(m)), list(range(m, m+r)), list(range(m+r, m+2*r))
        return s + x + s + y + s + x + y + x + y
    eligible = [i for i in range(m) if ds[i] >= h + 1]
    if eligible:
        c = eligible[-1]
        tails = [i for i in range(m) if i != c and ds[i] >= h + odd]
        if len(tails) >= guard:
            tail = take(tails, guard)
            excluded = {c, *tail}
            fronts = [i for i in range(m) if i not in excluded and ds[i] >= h]
            if len(fronts) > guard:
                front = take(fronts, guard)
                return short_frame(ds, m, h, odd, fronts[-1], c, front, tail)
    return long_frame(ds, m, h, odd, width, guard)


def check():
    from itertools import combinations_with_replacement
    split_checks = 0
    for periods in combinations_with_replacement(range(-2, 3), 16):
        for need in (1, 2):
            x, y = list(range(8, 16)), list(range(8))
            if sum(d >= 0 for d in periods) < need:
                continue
            protect_middle(periods, x, y, 0, need)
            assert sorted(x + y) == list(range(16))
            assert sum(periods[i] >= 0 for i in y) >= need
            split_checks += 1
    rng = Random(2183)
    counts = [0, 0]
    # The two long classes have density 1/4 each. Test both frames at equality.
    for odd in (0, 1):
        h = 800
        early, late = 2*h - 4, 2*h + 4 + 4*odd
        long = [early] * (early//4) + [late] * (late//4)
        for short in ([h] * (h//2),
                      [h-4] * ((h-4)//4) + [h+4] * ((h+4)//4)):
            ds = short + long
            scale = lcm(*set(ds))
            assert sum(scale//d for d in ds) == scale
            verify_schedule(3, ds, construct(short, long, require_bound=False))
            counts[odd] += 1
    for w in range(1, 6):
        for odd in (0, 1):
            for k in range(48):
                m, r = 50 * w + k, 165 * (w + 3)**2
                h = m + r
                if k % 3 == 0 and not odd:
                    # One above-center task can compensate one task from the other group.
                    short = [h + 1] + [h] * (m-1)
                    long = [2*h - 1] + [2*h] * (2*r-1)
                elif k % 3 == 1 and not odd:
                    short = [h] * m
                    long = [2*h + w] + [2*h] * (2*r-1)
                else:
                    short = [h + rng.randint(-w, w) for _ in range(m)]
                    if k % 2:
                        short = [h - rng.randint(0, w) for _ in range(m)]
                    long = [2*h + rng.randint(-w, w) for _ in range(r//2)]
                    long += [2*h+w] * (2*r + odd - len(long))
                rng.shuffle(short)
                rng.shuffle(long)
                ds = short + long
                scale = lcm(*set(ds))
                if sum(scale // d for d in ds) > scale:
                    continue
                verify_schedule(3, ds, construct(short, long, require_bound=False))
                counts[odd] += 1
    threshold_cases = 0
    for w, odd, branch, deficit in ((1, 0, "short", 0), (1, 1, "short", 0),
                                   (1, 0, "long", 0), (2, 1, "long", 0),
                                   (2, 0, "long", 1), (3, 1, "long", 2)):
        m = r = 85 * (w + 3)**2
        if deficit:
            r *= 8 if deficit == 1 else 15
        h, horizon = m + r, 2 * (m + r) + odd
        if branch == "short":
            short = [h + 1] * m if odd else [h + 1] + [h] * (m - 1)
            long = [horizon] * (2 * r + odd)
        elif deficit:
            short = [h - deficit] * m
            long = [horizon - 1] * r + [horizon + 2] * (r + odd)
        else:
            short = [h] * m
            long = ([horizon + 1] * (2 * r + 1) if odd
                    else [horizon + 1] + [horizon] * (2 * r - 1))
        verify_schedule(3, short + long, construct(short, long))
        threshold_cases += 1
    print(f"Verified {counts[0]} even, {counts[1]} odd, and {threshold_cases} threshold schedules.")
    print("Exhaustive boundary exchanges:", split_checks)


if __name__ == "__main__":
    check()
