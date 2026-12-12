"""Replay the grid windows and integer calendars in finite_resonant_fast.md."""

from fractions import Fraction as Q
from math import ceil


def grid_window_checks():
    count = 0
    for m in range(1, 16):
        for k in range(m + 1, 2 * m + 1):
            alpha = Q(m, k)
            for a in (Q(1, 5 * k), Q(1, 2 * k), Q(1, k)):
                if a + alpha >= 1:
                    continue
                dates = [a + Q(i, k) for i in range(3 * m) if i % m]
                cuts = sorted({Q(0), Q(1)} | {d % 1 for d in dates})
                for lo, hi in zip(cuts, cuts[1:]):
                    for phase in (lo, (lo + hi) / 2):
                        for start in (phase, 1 + phase):
                            assert sum(start < d <= start + 1 for d in dates) <= k - 1
                assert sum(d < 1 for d in dates) + 3 == k + (a < Q(1, k))
                count += 1
    return count


def check_word(word, deadlines):
    assert len(word) == 3 * len(deadlines)
    previous = [0] * len(deadlines)
    counts = [0] * len(deadlines)
    for day, label in enumerate(word, 1):
        assert day - previous[label] <= deadlines[label], (day, label, previous[label], deadlines[label])
        counts[label] += 1
        previous[label] = day
    assert all(k == 3 for k in counts)


def calendar(h, groups, boundary, *, exact_half=False, high_suffix=False):
    """Group zero is active. A boundary index fixes its block's middle visit at one."""
    total = sum(k for _, k in groups)
    d = h + total
    assert not (high_suffix and boundary is not None)
    deadlines = [d] * h
    if high_suffix:
        deadlines[-1] = d + 1
    rows = [[], [], []]
    fixed_half = None
    used_phases = set()
    eps = Q(1, 1000)
    for j, (m, k) in enumerate(groups):
        alpha = Q(m, k)
        a = Q(1, k) if boundary == j else Q(j + 2, 11 * k)
        assert Q(1, 2) <= alpha < 1
        assert j != 0 or a + alpha < 1
        phases = {(a + Q(i, k)) % 1 for i in range(k)}
        assert not phases & used_phases
        used_phases.update(phases)
        for i in range(m):
            label = len(deadlines)
            f = a + Q(i, k)
            deadlines.append(ceil(alpha * d) + 1)
            if j == 0 and i == 0:
                rows[0].extend([(0, label)] * 3)
                continue
            times = [f - eps, f + alpha - 2 * eps, f + 2 * alpha - 3 * eps]
            if j == boundary and f + alpha == 1:
                if exact_half:
                    assert alpha == Q(1, 2)
                    deadlines[label] = ceil(Q(d + 1, 2))
                    fixed_half = label
                    times = [f, Q(1), Q(3, 2) - eps]
                else:
                    assert alpha > Q(1, 2)
                    times = [f + eps, Q(1), 1 + alpha - eps]
            for t in times:
                if t == 1:
                    rows[0].append((h, label))
                else:
                    row = int(t)
                    rows[row].append((round((t - row) * h), label))

    if exact_half:
        assert fixed_half is not None
        midpoint = round(Q(h, 2))
        rows[0].remove((midpoint, fixed_half))
        earlier = sum(rank < midpoint for rank, _ in rows[0])
        rank = (d + 1) // 2 - 1 - earlier
        rows[0].append((rank, fixed_half))
    assert sum(Q(1, x) for x in deadlines) <= 1

    word = []
    for events in rows:
        events.sort()
        previous_rank = 0
        for rank, label in events:
            assert previous_rank <= rank <= h
            word.extend(range(previous_rank, rank))
            word.append(label)
            previous_rank = rank
        word.extend(range(previous_rank, h))
    check_word(word, deadlines)
    if exact_half:
        visits = [i for i, label in enumerate(word, 1) if label == fixed_half]
        assert visits[:2] == [(d + 1) // 2, d + 1]
    assert word.index(h - 1) + 1 <= d + high_suffix


def harmonic_half(h, m):
    d = h + 2 * m
    assert d % 2 == 0
    period = [None] * d
    for i in range(m):
        period[i] = period[i + d // 2] = h + i
    labels = iter(range(h))
    period = [next(labels) if x is None else x for x in period]
    counts = [0] * (h + m)
    word = []
    for label in period * 3:
        if counts[label] < 3:
            word.append(label)
            counts[label] += 1
    check_word(word, [d] * h + [d // 2] * m)


def main():
    cases = grid_window_checks()
    for h in (12000, 12001):
        calendar(h, [(5, 7)], 0)
        calendar(h, [(3, 4), (4, 5)], 1)
        calendar(h, [(2, 4), (3, 4)], 1)
        calendar(h, [(3, 6)], None, high_suffix=True)
        calendar(h, [(3, 6)], 0, exact_half=True)
    harmonic_half(12000, 3)
    print(f"Verified {cases} rational active grids and 11 complete integer calendars")


if __name__ == "__main__":
    main()
