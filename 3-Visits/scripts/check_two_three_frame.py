"""Lift two finite frames to macroscopic deadline bands about 2g and 3g."""
from math import lcm
from random import Random

from verify_theorems import verify_schedule


CUT = (3, 3, 2, 2, 1, 1)
A_DONOR = (
    ((10,20,30), (9,19,29), (5,15,22), (1,2,3), (6,16,23), (7,17,26)),
    ((4,18,31), (14,28,32), (13,27,33), (8,21,34), (11,24,35), (12,25,36)),
)
B_DONOR = (
    ((1,2,3), (7,16,22), (8,17,23), (9,18,27)),
    ((6,21,31), (5,20,32), (4,19,33), (15,30,34), (14,29,35),
     (13,28,36), (10,24,37), (11,25,38), (12,26,39)),
)


def earlier_blocks(date):
    if date == 0:
        return 0
    if date > 30:
        return 6
    row, column = divmod(date-1, 5)
    return row + (column+1 > CUT[row])


def audit_seed(seed):
    short, long = seed
    horizon = 30 + len(long)
    dates = sorted(t for triple in short+long for t in triple)
    assert dates == list(range(1, horizon+1))
    for period, triples in ((2, short), (3, long)):
        tolerance = 0 if (seed == A_DONOR) == (period == 2) else -1
        for triple in triples:
            assert triple[1] <= 30 and (triple[2] > 30) == (period == 3)
            for x, y in zip((0,)+triple, triple):
                step = earlier_blocks(y)-earlier_blocks(x)
                assert step < period or step == period and y-x <= 5*period+tolerance


def loose_word(g, w, a, b):
    columns = g-w
    lanes = [[] for _ in range(columns)]
    first_long = (a+1)//2
    for i in range(a):
        lanes[i//2].append(i)
    for j in range(b):
        lanes[first_long+j//3].append(a+j)
    word = []
    for row in range(9):
        for j, lane in enumerate(lanes):
            period = 2 if j < first_long else 3
            if row < 3*period and row % period < len(lane):
                word.append(lane[row % period])
    return word


def construct(g, w, short, long):
    """Return the schedule and its construction branch; also accept smaller certified inputs."""
    a, b = len(short), len(long)
    if w < 1 or g <= w or any(abs(d-2*g) > w for d in short) or any(abs(d-3*g) > w for d in long):
        raise ValueError("period outside its band")
    common = lcm(*set(short+long))
    if sum(common//d for d in short+long) > common:
        raise ValueError("density exceeds one")
    total = 3*a+2*b
    if total <= 6*(g-w)-7:
        return loose_word(g, w, a, b), "loose"

    scale = 5*(w+1)
    if g < 50*scale+10 or a < 50*scale or b < 10*scale:
        raise ValueError("insufficient frame size or bulk multiplicities")
    good_a = [i for i, d in enumerate(short) if 3*d >= total]
    good_b = [a+j for j, d in enumerate(long) if 2*d >= total]
    if len(good_a) >= len(A_DONOR[0])*scale:
        seed, branch = A_DONOR, "A"
        extra_a = good_a[:len(seed[0])*scale]
        extra_b = list(range(a, a+len(seed[1])*scale))
    elif len(good_b) >= len(B_DONOR[1])*scale:
        seed, branch = B_DONOR, "B"
        extra_a = list(range(len(seed[0])*scale))
        extra_b = good_b[:len(seed[1])*scale]
    else:
        raise ValueError("neither frame has enough eligible tasks")

    special = set(extra_a+extra_b)
    ordinary_a = [i for i in range(a) if i not in special]
    ordinary_b = [a+j for j in range(b) if a+j not in special]
    a_groups = [ordinary_a[j::2] for j in range(2)]
    b_groups = [ordinary_b[j::3] for j in range(3)]

    frame = [None]*((30+len(seed[1]))*scale)
    for triples, group in zip(seed, (extra_a, extra_b)):
        for j, triple in enumerate(triples):
            block = group[j*scale:(j+1)*scale]
            for day in triple:
                frame[(day-1)*scale:day*scale] = block
    assert None not in frame
    word = []
    cursor = 0
    for r, cut in enumerate(CUT):
        border = (5*r+cut)*scale
        word.extend(frame[cursor:border])
        word.extend(a_groups[r%2])
        word.extend(b_groups[r%3])
        cursor = border
    word.extend(frame[cursor:])
    for group in b_groups:
        word.extend(group)
    return word, branch


if __name__ == "__main__":
    for seed in (A_DONOR, B_DONOR):
        audit_seed(seed)
    rng = Random(786)
    count = 0
    g, w = 4000, 8
    for alpha in range(2):
        for beta in range(3):
            a, b = g+alpha, 3*g//2+beta-3
            for branch in ("A", "B"):
                if branch == "A":
                    sa = [2*g+6-(i%3) for i in range(a)]
                    lb = [3*g-4-(j%2) for j in range(b)]
                else:
                    sa = [2*g-3-(i%2) for i in range(a)]
                    lb = [3*g+8-(j%2) for j in range(b)]
                rng.shuffle(sa)
                rng.shuffle(lb)
                word, actual = construct(g, w, sa, lb)
                assert actual == branch
                verify_schedule(3, sa+lb, word)
                count += 1
    # Four distinct actual periods at exact density one.
    for w in (4, 8, 12):
        g = 8000
        sa = [2*g-w]*((2*g-w)//4)+[2*g+w]*((2*g+w)//4)
        lb = [3*g-w]*((3*g-w)//4)+[3*g+w]*((3*g+w)//4)
        common = lcm(*set(sa+lb))
        assert sum(common//d for d in sa+lb) == common
        rng.shuffle(sa)
        rng.shuffle(lb)
        word, _ = construct(g, w, sa, lb)
        verify_schedule(3, sa+lb, word)
        count += 1
    # Exact density with only one category containing eligible tasks.
    for sign, branch in ((1, "A"), (-1, "B")):
        g, w = 8000, 8
        sa, lb = [], []
        for magnitude in (4, 8):
            d, e = 2*g+sign*magnitude, 3*g-sign*magnitude
            sa.extend([d]*(d//4))
            lb.extend([e]*(e//4))
        common = lcm(*set(sa+lb))
        assert sum(common//d for d in sa+lb) == common
        word, actual = construct(g, w, sa, lb)
        assert actual == branch
        verify_schedule(3, sa+lb, word)
        count += 1
    # A word at the sufficient theorem's numerical size bound.
    g, w = 8000, 1
    sa, lb = [2*g]*g, [3*g]*(3*g//2)
    word, _ = construct(g, w, sa, lb)
    verify_schedule(3, sa+lb, word)
    count += 1
    sa, lb = [3998]*1100, [5999]*700
    word, branch = construct(2000, 2, sa, lb)
    assert branch == "loose"
    verify_schedule(3, sa+lb, word)
    print(f"Verified both seeds, {count} lifted words, and an underloaded instance.")
