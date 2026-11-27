"""Three visits for flat long deadlines, using paths in three rows."""
from itertools import combinations_with_replacement
from math import lcm
from random import Random

from verify_theorems import verify_schedule


def construct(g, short):
    """Return a word for these short tasks and 2(g-len(short)) tasks of period 2g."""
    m = len(short)
    r = g-m
    if g < 1 or r < 0 or any(d <= 0 or d < g-1 for d in short):
        raise ValueError("outside the flat-long theorem")
    negatives = [i for i, d in enumerate(short) if d < g]
    h = len(negatives)
    if h and r < h+2:
        raise ValueError("insufficient free columns for the packet construction")
    denominator = lcm(g, *set(short))
    if sum(denominator//d for d in short) > m*(denominator//g):
        raise ValueError("density exceeds one")

    # Each effective positive drift pays for its own packet or for an odd path.
    budget = h+1 if h else 0
    even, odd = [], []
    for i, d in enumerate(short):
        value = min(max(0, d-g), budget)
        if value:
            (odd if value % 2 else even).append((i, value))
            budget -= value
    assert budget == 0
    slots = [[], [], []]
    used = set(negatives)
    extra_negative = h > 0 and not odd
    markers = iter(negatives + ([None] if extra_negative else []))

    def add_packet(items, edges, middle, weight):
        rows = [[None]*(2*weight+1) for _ in range(3)]
        for j, (i, _) in enumerate(items):
            used.add(i)
            for row, col in enumerate((edges[j], middle[j], edges[j+1])):
                assert rows[row][col] is None
                rows[row][col] = i
        for end in range(2, 2*weight+1, 2):
            task = next(markers)
            for row in range(3):
                assert rows[row][end-row] is None
                rows[row][end-row] = task
        for row, packet in zip(slots, rows):
            row.extend(packet)

    for i, value in even:
        add_packet([(i, value)], [0, 2*value], [value], value)

    if odd:
        weight = sum(v for _, v in odd)-1
        edges = [0]
        for _, value in odd[:-1]:
            edges.append((edges[-1] if len(edges) > 1 else -1)+2*value)
        edges.append(2*weight)
        middle = [left+value for left, (_, value) in zip(edges, odd)]
        middle[0] -= 1
        add_packet(odd, edges, middle, weight)

    assert list(markers) == []
    stationary = [i for i in range(m) if i not in used]
    for row in slots:
        row.extend(stationary)
        assert len(row) <= g
        row.extend([None]*(g-len(row)))
    assert not h or slots[0][-1] is None or short[slots[0][-1]] >= g

    return _word(g, m, slots)


def _word(g, m, slots):
    r = g-m
    first_half = list(range(m, m+r))
    other_half = list(range(m+r, m+2*r))
    block = []
    for row, tasks in zip(slots, (first_half, other_half, first_half)):
        next_task = iter(tasks)
        block.extend(next(next_task) if i is None else i for i in row)
        assert list(next_task) == []
    return block + other_half + first_half + other_half


def construct_odd_displacements(g, short):
    """Use odd effective positive and negative displacements on two interleaved paths."""
    m = len(short)
    r = g-m
    if not (g >= m and g > 0) or any(d <= 0 for d in short):
        raise ValueError("invalid calendar or periods")
    negatives = [(i, (g-d) | 1) for i, d in enumerate(short) if d < g]
    if not negatives:
        return construct(g, short)
    debt = sum(q for _, q in negatives)
    maximum = max(q for _, q in negatives)
    if r < 2*debt+maximum+3:
        raise ValueError("insufficient free columns")
    selected = []
    redeemed = 0
    for i, d in enumerate(short):
        if d <= g or redeemed >= debt+1:
            continue
        positive_cap = d-g if (d-g) % 2 else d-g-1
        remaining = debt+1-redeemed
        value = min(positive_cap, remaining | 1)
        selected.append((i, value))
        redeemed += value
    if redeemed < debt+1:
        raise ValueError("insufficient odd positive drift")
    weight = redeemed-1
    if weight > debt:
        assert weight == debt+1
        negatives.append((None, 1))

    edges = [0]
    partial_sum = 0
    for _, value in selected[:-1]:
        partial_sum += value
        edges.append(2*partial_sum-1)
    edges.append(2*weight)
    slots = [[None]*(2*weight+1) for _ in range(3)]
    for j, (i, positive) in enumerate(selected):
        mid = edges[j]+positive-(j == 0)
        for row, col in zip(slots, (edges[j], mid, edges[j+1])):
            assert row[col] is None
            row[col] = i
    left = 0
    for i, q in negatives:
        for row, col in zip(slots, (left+2*q, left+q, left)):
            assert row[col] is None
            row[col] = i
        left += 2*q
    used = {i for i, _ in negatives} | {i for i, _ in selected}
    stationary = [i for i in range(m) if i not in used]
    for row in slots:
        row.extend(stationary)
        assert len(row)+maximum <= g
        row.extend([None]*(g-len(row)))
    return _word(g, m, slots)


def check(g, short):
    r = g - len(short)
    word = construct(g, short)
    verify_schedule(3, list(short)+[2*g]*(2*r), word)


if __name__ == "__main__":
    exact = 0
    for g in range(2, 15):
        for m in range(1, g+1):
            for offsets in combinations_with_replacement((-1, 0, 1, 2, 3, 4), m):
                h = offsets.count(-1)
                if h and g-m < h+2:
                    continue
                short = [g+x for x in offsets]
                denominator = lcm(g, *set(short))
                if sum(denominator//d for d in short) <= m*(denominator//g):
                    check(g, short)
                    exact += 1
    rng = Random(371)
    wide = 0
    for _ in range(200):
        g = rng.randrange(100, 650)
        h = rng.randrange(1, g//5)
        values = [rng.randrange(1, 20) for _ in range(rng.randrange(2, 20))]
        short = [g-1]*h + [g+v for v in values] + [g]*rng.randrange(g//4)
        denominator = lcm(g, *set(short))
        if sum(denominator//d for d in short) <= len(short)*(denominator//g):
            rng.shuffle(short)
            check(g, short)
            wide += 1
    print(f"Verified {exact} exact small words and {wide} wider examples.")


    odd = 0
    for _ in range(240):
        magnitudes = [rng.randrange(1, 33) for _ in range(rng.randrange(2, 13))]
        debt = sum(q | 1 for q in magnitudes)
        g = 3*debt + max(magnitudes) + 170
        offsets = [-q for q in magnitudes]
        missing = debt+1+rng.randrange(0, 5)
        while missing > 0:
            value = rng.randrange(1, 30)
            offsets.append(value)
            missing -= value if value % 2 else value-1
        short = [g+x for x in offsets] + [g]*rng.randrange(10, 50)
        rng.shuffle(short)
        word = construct_odd_displacements(g, short)
        verify_schedule(3, short+[2*g]*(2*(g-len(short))), word)
        odd += 1
    print(f"Verified {odd} words with variable negative displacements.")
