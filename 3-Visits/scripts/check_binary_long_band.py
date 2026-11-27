"""Finite schedules for balanced multiplicities near the ratio 1:2."""

from math import lcm
from random import Random


def two_orders(tasks, offsets, stride, sizes):
    """Move a batch of donors across negative tasks. Sizes are displacement caps in ranks."""
    donors = sorted((t for t in tasks if offsets[t] > 0),
                    key=offsets.__getitem__, reverse=True)
    neutral = [t for t in tasks if offsets[t] == 0]
    need = {k: [] for k in sizes}
    for t in tasks:
        if offsets[t] < 0:
            k = next(k for k in sizes if k * stride >= -offsets[t])
            need[k].append(t)
    first, last = [], []
    p = 0
    for k in sizes:
        i = 0
        while i < len(need[k]):
            batch = donors[p:p + k]
            if len(batch) != k:
                raise AssertionError("insufficient donors")
            p += k
            capacity = offsets[batch[-1]] // stride
            moving = need[k][i:i + capacity]
            i += len(moving)
            first.extend(batch + moving)
            last.extend(moving + batch)
    return first + donors[p:] + neutral, last + donors[p:] + neutral


def construct(g, m, deadlines, width):
    ds = list(deadlines)
    r = g - m
    if not (1 <= width < g and len(ds) == 2 * r and
            (m >= 27 * width or (m >= 2 * width and r >= 5 * width)) and
            all(abs(d - 2 * g) <= width for d in ds)):
        raise ValueError("parameters outside the balanced-band theorem")
    scale = lcm(g, *set(ds))
    if m * (scale // g) + sum(scale // d for d in ds) > scale:
        raise ValueError("density exceeds one")
    if not ds:
        return list(range(m)) * 3
    offsets = [0] * m + [d - 2 * g for d in ds]
    longs = sorted(range(m, m + 2 * r), key=offsets.__getitem__)
    y, x = longs[:r], longs[r:]
    deficit = -min(offsets[t] for t in x)
    stride = 1
    if deficit <= 0:
        first = last = x
    else:
        if r < 5 * width:
            step = (10 * width + r - 1) // r
            stride = deficit if deficit <= 2 * step else step
        cap = (deficit + stride - 1) // stride
        if cap == 3 and stride > 1:
            sizes = [1, 2, 3]
        else:
            sizes = sorted({max(1, cap // 2), cap})
        first, last = two_orders(x, offsets, stride, sizes)
    positions = [width + j * stride for j in range(r)]
    assert positions[-1] < g - width
    def row(order):
        result = [None] * g
        for p, task in zip(positions, order):
            result[p] = task
        shorts = iter(range(m))
        return [next(shorts) if t is None else t for t in result]
    return row(first) + row(y) + row(last) + y + last + y


def verify(g, m, ds, w):
    limits = [g] * m + ds
    hits = [[] for _ in limits]
    for i, t in enumerate(construct(g, m, ds, w), 1):
        hits[t].append(i)
    for d, visits in zip(limits, hits):
        assert len(visits) == 3
        i, j, k = visits
        assert max(i, j - i, k - j) <= d, (d, visits)


def check():
    rng = Random(21643)
    checked = 0
    strata = [0, 0, 0]
    for w in (1, 2, 3, 7, 13, 29, 55):
        for r in (1, 2, w, 2 * w, 5 * w - 1, 5 * w, 7 * w):
            m = (27 if r < 5 * w else 2) * w
            g = m + r
            h = 2 * g
            scale = lcm(*range(h - w, h + w + 1))
            for _ in range(40):
                ds = [h + w] * (2 * r)
                remaining = (2 * r) * (scale // h - scale // (h + w))
                depth = rng.randint(1, w)
                for j in range(2 * r):
                    d = rng.randint(h - depth, h + w) if j > r else h - depth
                    cost = scale // d - scale // (h + w)
                    if cost <= remaining:
                        ds[j] = d
                        remaining -= cost
                deficit = h - sorted(ds)[r]
                if deficit > 0:
                    step = (10 * w + r - 1) // r
                    strata[0 if r >= 5 * w else (1 if deficit <= 2 * step else 2)] += 1
                rng.shuffle(ds)
                verify(g, m, ds, w)
                checked += 1
    assert all(strata)
    print("Verified profiles:", checked)
    print("Nontrivial upper-half deficits, contiguous / full stride / intermediate stride:", *strata)


if __name__ == "__main__":
    check()
