"""Three visits for periods 2g, 3g, e with k copies of the third period."""

from collections import Counter
from verify_theorems import verify_schedule


# Width, row-major word. X marks one of the third-period tasks.
SEEDS = (
    (1, "abababXXX"),
    (3, "aaaAbcBCDXbcABCbDcXXABCD"),
    (3, "aaabcdXABbcdXbAcBdXAB"),
    (3, "XXXabcABCabcAaBbCcABC"),
)


def audit_seeds():
    for cost, (width, word) in enumerate(SEEDS):
        assert set(Counter(word).values()) == {3}
        labels = set(word)-{"X"}
        count_a = sum(x.islower() for x in labels)
        assert 6*width-3*count_a-2*(len(labels)-count_a) == cost
        for x in labels:
            dates = [0]+[t for t, y in enumerate(word, 1) if y == x]
            period = 2 if x.islower() else 3
            assert max(b-a for a, b in zip(dates, dates[1:])) <= period*width
        assert [i for i, ch in enumerate(word, 1) if ch == "X"] == (
            [7,8,9], [10,19,20], [7,13,19], [1,2,3]
        )[cost]


def construct(g, a, b, k, e):
    """Return task indices for [2g]*a + [3g]*b + [e]*k."""
    deficit = 6*g-3*a-2*b
    if min(g,k,e) < 1 or min(a,b) < 4*k or e*deficit < 6*g*k:
        raise ValueError("outside the macroscopic-clock absorption theorem")
    if deficit >= 3*k:
        parts = [(3,k)]
    else:
        j, remainder = divmod(deficit, k)
        parts = [(j,k-remainder)]
        if remainder:
            parts.append((j+1,remainder))
    next_a, next_b, next_x = 0, a, a+b
    groups = []
    used_columns = 0
    for cost, copies in parts:
        width, word = SEEDS[cost]
        labels = sorted(set(word)-{"X"})
        assignments = {"X": list(range(next_x, next_x+copies))}
        next_x += copies
        for ch in labels:
            if ch.islower():
                assignments[ch] = list(range(next_a,next_a+copies))
                next_a += copies
            else:
                assignments[ch] = list(range(next_b,next_b+copies))
                next_b += copies
        groups.append((width, word, assignments))
        used_columns += width*copies
    assert next_a <= a and next_b <= a+b and next_x == a+b+k
    full_a, odd_a = divmod(a-next_a,2)
    full_b, rem_b = divmod(a+b-next_b,3)
    lanes = []
    for _ in range(full_a):
        lanes.append([next_a,next_a+1]*3)
        next_a += 2
    for _ in range(full_b):
        lanes.append([next_b,next_b+1,next_b+2]*3)
        next_b += 3
    available = g-used_columns
    if odd_a and rem_b == 1 and len(lanes)+2 > available:
        lanes.append([next_a,next_b]*3)
    else:
        if odd_a:
            lanes.append([next_a]*3)
        if rem_b:
            lanes.append(list(range(next_b,next_b+rem_b))*3)
    assert len(lanes) <= available

    out = []
    for row in range(9):
        for width, word, assignments in groups:
            for ch in word[row*width:(row+1)*width]:
                out.extend(assignments[ch])
        out.extend(lane[row] for lane in lanes if row < len(lane))
    return out


if __name__ == "__main__":
    audit_seeds()
    checked = 0
    bands = Counter()
    for k in range(1,8):
        for g in range(1,8*k+8):
            for a in range(4*k,2*g):
                largest_b = (6*g-3*a-1)//2
                for b in range(4*k,largest_b+1):
                    deficit = 6*g-3*a-2*b
                    e = (6*g*k+deficit-1)//deficit
                    word = construct(g,a,b,k,e)
                    verify_schedule(3,[2*g]*a+[3*g]*b+[e]*k,word)
                    bands[min(3,deficit//k)] += 1
                    checked += 1
    assert len(bands)==4
    print(f"Verified 4 seeds and {checked:,} schedules across the four capacity ranges.")
