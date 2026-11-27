"""An arbitrary outlier with a narrow ordinary band, or two integer-harmonic bulk periods."""

from math import lcm
from random import Random

from check_binary_rank_sweep import packet_rows
from check_linear_single_cluster import frame_scale
from check_one_long import one_long_word
from second_minimum import construct_second_minimum
from check_upper_deadline import construct as upper_deadline_word, two_period_word
from verify_theorems import verify_schedule


def harmonic(g, factor, m, n, e):
    if min(g, factor, e) < 1 or min(m, n) < 0:
        raise ValueError("invalid periods or counts")
    h = g * factor
    r, free = g - m, factor * (g - m) - n
    if e * free < h:
        raise ValueError("density exceeds one")
    if not m or not n or factor == 1:
        return two_period_word([g] * m + [h] * n + [e])
    x = m + n
    if free == 1:
        visits = [0, h, 2 * h]
    elif free == 2:
        if r == 1 and factor % 2:
            if factor == 3:
                return construct_second_minimum([g] * m + [h, e])
            return list(range(m)) + [x] + (list(range(m)) + [x]) * 2 + list(range(m, m + n)) * 3
        visits = [0, h // 2, h]
    else:
        visits = [j * g // r for j in range(3)]
    protected = {t % g for t in visits}
    short_phases = [j for j in range(g) if j not in protected][:m]
    assert len(short_phases) == m
    blocked = set(short_phases)
    reserved = {t % h for t in visits}
    long_phases = [j for j in range(h) if j % g not in blocked and j not in reserved][:n]
    assert len(long_phases) == n
    events = [(t, x) for t in visits]
    for i, p in enumerate(short_phases):
        events.extend((p + j * g, i) for j in range(3))
    for i, p in enumerate(long_phases):
        events.extend((p + j * h, m + i) for j in range(3))
    return [i for _, i in sorted(events)]


def cluster_frame(ds, width, outlier=None):
    n = len(ds)
    if min(ds) >= n:
        return list(range(n)) * 3
    if max(ds) <= n + 1:
        return upper_deadline_word(ds)
    if sum(d > n for d in ds) == 1:
        return one_long_word(ds)
    slopes = [max(-width, min(width, d - n)) for d in ds]
    k = frame_scale(slopes)
    if k:
        high = [i for i, s in enumerate(slopes) if s >= 2 * k][:3 * k]
        suffix, late = high[:k], high[k:]
    else:
        k = 1
        final = max(range(n), key=ds.__getitem__)
        other = next(i for i, d in enumerate(ds) if i != final and d > n)
        third = next(i for i, d in enumerate(ds) if i not in (final, other) and d >= n)
        suffix, late = [final], [third, other]
    excluded = set(suffix + late)
    fast_outlier = outlier is not None and ds[outlier] < n - width
    early = [outlier] if fast_outlier else []
    excluded.update(early)
    fixed = [i for i, s in enumerate(slopes) if i not in excluded and s >= -k][:width - k]
    assert len(fixed) == width - k
    excluded.update(fixed)
    early.extend([i for i in range(n) if i not in excluded][:k - len(early)])
    excluded.update(early)
    caps = {i: min(s, 2 * k + 1) + k for i, s in enumerate(slopes) if i not in excluded}
    assert sum(caps.values()) >= 6 * width * (3 * k + 1)
    rows = packet_rows(caps, {})
    for row in rows:
        row.extend(fixed + suffix)
    a, b, c = rows
    return ([i for i in early for _ in range(3)] + a[:-k] + late + a[-k:]
            + b + late + c + late)


def one_outlier(ordinary, e):
    ordinary = list(ordinary)
    ds = ordinary + [e]
    n = len(ds)
    if min(ds) < 1:
        raise ValueError("positive deadlines required")
    scale = lcm(*set(ds))
    if sum(scale // d for d in ds) > scale:
        raise ValueError("density exceeds one")
    if min(ordinary, default=n) >= n - 1:
        return construct_second_minimum(ds)
    w = max((abs(d - n) for d in ordinary), default=0)
    width = max(2, w)
    if n < 200 * (width + 2):
        raise ValueError("below the uniform outlier bound")
    if e >= 3 * n - 2:
        return cluster_frame(ordinary, width + 1) + [n - 1] * 3
    return cluster_frame(ds, width, n - 1)


def check():
    count = 0
    for g in range(1, 21):
        for factor in range(1, 12):
            h = g * factor
            for m in range(g):
                for n in range(factor * (g - m)):
                    free = factor * (g - m) - n
                    e = (h + free - 1) // free
                    ds = [g] * m + [h] * n + [e]
                    verify_schedule(3, ds, harmonic(g, factor, m, n, e))
                    count += 1
    rng = Random(22137)
    cluster = 0
    for w in (2, 3, 8, 21, 63):
        n = 200 * (w + 2)
        for e in (max(2, n // w), n // 2, n - w - 1, n + w + 1, 2 * n, 3 * n - 3, 5 * n):
            scale = lcm(*range(n - w, n + w + 1), e)
            ds = [n + w] * (n - 1)
            credit = scale - scale // e - (n - 1) * (scale // (n + w))
            for j in range(n - 1):
                d = n - w if j < n // 3 else rng.randint(n - w, n + w)
                cost = scale // d - scale // (n + w)
                if cost <= credit:
                    ds[j] = d
                    credit -= cost
            rng.shuffle(ds)
            verify_schedule(3, ds + [e], one_outlier(ds, e))
            cluster += 1
    print("Verified integer-harmonic / single-band outlier profiles:", count, cluster)


if __name__ == "__main__":
    check()
