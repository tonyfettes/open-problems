"""Construct 3-Visits schedules for 2p jobs of period 2g and 3q near 3g, g=p+q."""

from collections import Counter
from random import Random

from check_binary_long_band import two_orders


def bounds(w):
    slack = 3 * (w + 2) ** 3
    max_segment = 6 * (slack + 4 * w)
    return slack, max_segment, 6 * w * w * max_segment


def sparse_pair(ds, negative, q):
    """Embed a list of signed jumps with sum zero into disjoint permutation cycles."""
    moves = [(t, ds[t]) for t in negative]
    remaining = -sum(jump for _, jump in moves)
    for t, d in enumerate(ds):
        if remaining and d > 0:
            jump = min(remaining, d)
            moves.append((t, jump))
            remaining -= jump
    assert remaining == 0
    selected = {t for t, _ in moves}
    unused = iter(t for t in range(len(ds)) if t not in selected)
    first, last = [], []
    path, incoming, at = [0], [], {0: 0}
    for t, jump in moves:
        end = path[-1] + jump
        if end not in at:
            at[end] = len(path)
            path.append(end)
            incoming.append(t)
            continue
        j = at[end]
        vertices = path[j:]
        labels = incoming[j:] + [t]
        left = min(vertices)
        length = max(vertices) - left + 1
        x, y = [None] * length, [None] * length
        for v, z, label in zip(vertices, vertices[1:] + vertices[:1], labels):
            x[v - left], y[z - left] = label, label
        for k in range(length):
            if x[k] is None:
                x[k] = y[k] = next(unused)
        first += x
        last += y
        for v in path[j + 1:]:
            del at[v]
        del path[j + 1:]
        del incoming[j:]
    assert len(path) == 1 and len(first) <= q
    padding = [next(unused) for _ in range(q - len(first))]
    other = list(unused)
    return [(first + padding, last + padding), (other[:q], other[:q]), (other[q:], other[q:])]


def dense_pairs(offsets, w, q):
    cnt = Counter(offsets)
    lo = max((d for d in cnt if d < 0), key=cnt.__getitem__)
    hi = max((d for d in cnt if d > 0), key=cnt.__getitem__)
    slack, _, _ = bounds(w)
    unit = 6 * (hi - lo)
    length = unit * ((6 * (slack + 2 * w) + unit - 1) // unit)
    bank = {d: [t for t, v in enumerate(offsets) if v == d] for d in (lo, hi)}
    used = set()
    active = []
    for role in range(3):
        goal = -5 if role != 1 else (6 if hi == 1 else 7)
        rich = length * (goal - 6 * lo) // unit
        labels = [bank[hi].pop() for _ in range(rich)] + [bank[lo].pop() for _ in range(length - rich)]
        used.update(labels)
        shift = -1 if role != 1 else 1
        effective = {t: offsets[t] - shift for t in labels}
        sizes = sorted({-v for v in effective.values() if v < 0})
        active.append(two_orders(labels, effective, 1, sizes))
    rest = sorted((t for t in range(3 * q) if t not in used), key=offsets.__getitem__)
    result = []
    for role in range(3):
        labels = rest[role::3]
        sizes = sorted({-offsets[t] for t in labels if offsets[t] < 0})
        x, y = two_orders(labels, offsets, 1, sizes)
        a, b = active[role]
        result.append((a + x, b + y))
    return result, length


def construct(p, q, long_deadlines, w):
    g = p + q
    ds = list(long_deadlines)
    if w < 1 or p < 2 * w + 1 or q < 1 or len(ds) != 3 * q or any(abs(d - 3 * g) > w for d in ds):
        raise ValueError("invalid lane counts or band")
    offsets = [d - 3 * g for d in ds]
    if sum(offsets) < 0:
        raise ValueError("the average long deadline is below 3g")
    negative = [t for t, d in enumerate(offsets) if d < 0]
    deficit = -sum(offsets[t] for t in negative)
    if 2 * deficit <= q:
        pairs, length = sparse_pair(offsets, negative, q), 0
    else:
        _, bank, guaranteed = bounds(w)
        c = Counter(offsets)
        if min(max(c[d] for d in range(-w, 0)), max(c[d] for d in range(1, w + 1))) < 3 * bank:
            raise ValueError(f"insufficient repetitions for the dense construction; q >= {guaranteed} suffices")
        pairs, length = dense_pairs(offsets, w, q)
    result = []
    for i in range(6):
        row = [None] * g
        labels = pairs[i % 3][i // 3]
        for j, t in enumerate(labels):
            pos = w + 1 + j - int(i % 2 == 1 and j < length)
            row[pos] = 2 * p + t
        a = iter(range((i % 2) * p, (i % 2 + 1) * p))
        result.extend(next(a) if t is None else t for t in row)
    for _, last in pairs:
        result.extend(2 * p + t for t in last)
    return result


def verify(p, q, offsets, w):
    g = p + q
    ds = [3 * g + v for v in offsets]
    word = construct(p, q, ds, w)
    n = 2 * p + 3 * q
    assert len(word) == 3 * n
    hits = [[] for _ in range(n)]
    for j, t in enumerate(word, 1):
        hits[t].append(j)
    for d, visits in zip([2 * g] * (2 * p) + ds, hits):
        assert len(visits) == 3
        a, b, c = visits
        assert max(a, b - a, c - b) <= d


def check():
    rng = Random(236117)
    sparse = dense = 0
    for w in range(1, 9):
        for _ in range(35):
            q = rng.randint(5 * w, 20 * w)
            p = rng.randint(2 * w + 1, 10 * w)
            ds = [-rng.randint(1, w) for _ in range(rng.randint(0, q // (2 * w)))]
            deficit = -sum(ds)
            ds.extend([w] * (deficit // w + 2))
            ds.extend([0] * (3 * q - len(ds)))
            rng.shuffle(ds)
            verify(p, q, ds, w)
            sparse += 1
    for w in (1, 2, 3):
        _, bank, _ = bounds(w)
        for hi in {1, w}:
            for lo in {-1, -w}:
                q = (2 * w + 2) * bank
                neg = (3 * q * hi - 3 * w * w) // (hi - lo)
                ds = [lo] * neg + [hi] * (3 * q - neg)
                rng.shuffle(ds)
                verify(2 * w + 1, q, ds, w)
                dense += 1
    for w in (1, 2):
        _, _, q = bounds(w)
        ds = list(range(-w, w + 1)) * (3 * q // (2 * w + 1))
        ds += [0] * (3 * q - len(ds))
        rng.shuffle(ds)
        verify(2 * w + 1, q, ds, w)
        dense += 1
    print("Verified sparse / dense cases:", sparse, dense)


if __name__ == "__main__":
    check()
