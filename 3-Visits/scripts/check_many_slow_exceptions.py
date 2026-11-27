"""A three-row construction for a common deadline with nearly 3r other tasks."""

from fractions import Fraction
from random import Random

from exceptional_calendar import Calendar
from check_exceptional_calendar import replay


def construct(d, r, periods):
    k = len(periods)
    if not (r >= 1 and d >= 1000*r*r and 47*r <= 16*k <= 48*r):
        raise ValueError("outside the scale or count range")
    if not periods or min(periods) <= 0 or max(periods) > 3*d+6*r:
        raise ValueError("outside the deadline range")
    if sum(Fraction(d, t) for t in periods) > r:
        raise ValueError("density exceeds one")

    order = sorted(range(k), key=periods.__getitem__)
    median = periods[order[(k-1)//2]]
    tau = max(0, 3*d-median)
    buffer = 8*r
    triples = [[] for _ in periods]
    finish, twice, middle, slow = [], [], [], []
    for label in order:
        t = periods[label]
        if t < d+tau+buffer:
            finish.append(label)
        elif 2*t < 3*d+2*buffer:
            twice.append(label)
        elif 2*t < 5*d+2*buffer:
            middle.append(label)
        else:
            slow.append(label)

    # Early and late columns each leave prescribed slots for the longest jobs.
    early = list(range(1, 3*len(finish)+1))
    late = list(range(d-tau-len(twice)+1, d-tau+1))
    centre = list(range(d//2+1, d//2+1+r-len(early)-len(late)))
    for i, label in enumerate(finish):
        triples[label] = early[3*i:3*i+3]
    for label, p in zip(twice, late):
        triples[label] = [p, d+p]
    outer = [row*d+p for row in (1,2) for p in early] + [2*d+p for p in late]
    for t in outer:
        label = slow.pop()
        assert periods[label] >= median
        triples[label] = [t]
    for i, label in enumerate(middle):
        triples[label] = [d+centre[i]]
    remaining = centre + [d+p for p in centre[len(middle):]] + [2*d+p for p in centre]
    assert len(slow) <= len(remaining)
    for label, t in zip(slow, remaining):
        triples[label] = [t]
    day = 3*d
    for _ in range(2):
        for dates in triples:
            if len(dates) < 3:
                day += 1
                dates.append(day)

    holes = sorted(early+late+centre)
    assert len(set(holes)) == len(holes) == r
    bounds = zip([0]+holes, holes+[d+1])
    pins = tuple((u+1,v-1) for u,v in bounds if u+1 <= v-1)
    return Calendar(d, pins, tuple(tuple(dates) for dates in triples))


def check():
    rng = Random(543)
    cases = 0
    classes = set()
    positive_tau = False
    for r in (1, 6, 16, 32, 64, 96, 128):
        d = 12000*r*r
        for h in range(r//16+1):
            k = 3*r-h
            # Distribute the h units of excess reciprocal load in arbitrary parcels.
            for mode in range(12):
                base = 1000
                spread = 500*h//k if mode >= 9 else 0
                w = [base+spread]*k
                for j in range(base*h-k*spread):
                    if mode == 0:
                        index = 0
                    elif mode == 1:
                        index = j//base
                    elif mode == 2:
                        index = j//1850
                    elif mode >= 9:
                        index = rng.randrange(mode-8)
                    else:
                        index = rng.randrange(max(1, min(k, 2**(mode-3))))
                    w[index] += 1
                limits = [(3*base*d+x-1)//x for x in w]
                if mode in (4,6):
                    limits[-1] = 3*d+6*r
                rng.shuffle(limits)
                witness = construct(d, r, limits)
                replay(witness, d, d-r, limits)
                positive_tau |= sorted(limits)[(k-1)//2] < 3*d
                classes.update(sum(t <= 3*d for t in dates) for dates in witness.triples)
                cases += 1
    assert classes == {1,2,3}
    assert positive_tau
    print(f"Replayed {cases} schedules, including all three early-visit counts.")


if __name__ == "__main__":
    check()
