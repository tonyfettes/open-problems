"""Construct a pinned three-row calendar when 13r/5 <= k <= 3r."""

from fractions import Fraction
from random import Random

from exceptional_calendar import Calendar
from check_exceptional_calendar import replay


def construct(d, r, periods):
    k = len(periods)
    if not (r >= 1 and d >= 1000*r*r and 13*r <= 5*k <= 15*r):
        raise ValueError("outside the scale or count range")
    if not periods or min(periods) <= 0 or max(periods) > 3*d+6*r:
        raise ValueError("outside the deadline range")
    if sum(Fraction(d, t) for t in periods) > r:
        raise ValueError("density exceeds one")

    order = sorted(range(k), key=periods.__getitem__)
    donor_count = max(1, 3*r//5)
    donor_deadline = periods[order[k-donor_count]]
    tau = max(0, 3*d - donor_deadline)
    buffer = 8*r
    triples = [[] for _ in periods]
    fast, whole, twice, middle, pairs, slow = [], [], [], [], [], []
    for label in order:
        e = periods[label]
        if e < d:
            fast.append(label)
        elif e < d+tau+buffer:
            whole.append(label)
        elif 2*e < 3*d+2*buffer:
            twice.append(label)
        elif e < 2*d+tau+buffer:
            middle.append(label)
        elif 2*e < 5*d+2*buffer:
            pairs.append(label)
        else:
            slow.append(label)
    if len(pairs) % 2:
        middle.append(pairs.pop())

    n_late = len(twice) + len(pairs)//2
    early = list(range(1, 3*len(fast)+1))
    late = list(range(d-tau-n_late+1, d-tau+1))
    centre = list(range(d//2+1, d//2+1+r-len(early)-n_late))

    for i, label in enumerate(fast):
        triples[label] = early[3*i:3*i+3]
    for label, p in zip(twice, late):
        triples[label] = [p, d+p]
    for i, p in enumerate(late[len(twice):]):
        triples[pairs[2*i]] = [p]
        triples[pairs[2*i+1]] = [d+p]
    early_visits = k + 2*(len(fast)+len(whole)) + len(twice)
    idle = 3*r - early_visits
    assert idle >= 0
    for p in late[:max(0, n_late-idle)]:
        label = slow.pop()
        assert periods[label] >= donor_deadline
        triples[label] = [2*d+p]

    for i, label in enumerate(whole):
        p = centre[i]
        triples[label] = [p, d+p, 2*d+p]
    unused = centre[len(whole):]
    for i, label in enumerate(middle):
        triples[label] = [d+unused[i]]
    remaining = unused + [d+p for p in unused[len(middle):]] + [2*d+p for p in unused]
    remaining.extend(row*d+p for row in (1, 2) for p in early)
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
    # At the exact 13r/5 boundary, force all six groups and both parity cases.
    r = 35
    d = 1000*r*r + 1
    k = 13*r//5
    for count in (2, 3):
        limits = [19*d//20, d, 7*d//5, 9*d//5] + [23*d//10]*count
        limits += [299*d//100]*(k-len(limits))
        witness = construct(d, r, limits)
        replay(witness, d, d-r, limits)
        a, b = (witness.triples[i][0] for i in (4, 5))
        assert b == a+d and a > 9*d//10
        if count % 2:
            assert 3*d//2 <= witness.triples[6][0] < 8*d//5

    # Exact density and count, with 2r/5 unusable late dates kept idle.
    d = 1000*r*r
    limits = [5*d//2]*(2*r) + [3*d]*(3*r//5)
    witness = construct(d, r, limits)
    replay(witness, d, d-r, limits)
    assert sum(2*d < t <= 3*d for dates in witness.triples for t in dates) == 3*r//5

    rng = Random(543)
    cases = 3
    extended = 3
    classes = set()
    positive_tau = False
    for r in (1, 6, 16, 32, 64, 96, 128):
        d = 1000*r*r
        for h in range(2*r//5+1):
            k = 3*r-h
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
                if mode in (4, 6):
                    limits[-1] = 3*d+6*r
                rng.shuffle(limits)
                witness = construct(d, r, limits)
                replay(witness, d, d-r, limits)
                assert sum(b-a+1 for a, b in witness.pinned_ranges) == d-r
                positive_tau |= sorted(limits)[k - max(1, 3*r//5)] < 3*d
                classes.update(sum(t <= 3*d for t in dates) for dates in witness.triples)
                cases += 1
                extended += 16*k < 47*r
    assert classes == {1, 2, 3} and positive_tau and extended > 2
    print(f"Replayed {cases} schedules, including {extended} below 47r/16 "
          f"and both pairing parities at 13r/5.")


if __name__ == "__main__":
    check()
