"""Two near-2:3 periods, one shortened, together with a third arbitrary period."""

from itertools import islice

from check_sparse_exact_two_three import SEEDS
from check_two_three_frame import A_DONOR, B_DONOR, CUT
from verify_theorems import verify_schedule


CUT9 = CUT+(0,0,0)


def audit_outer_seeds():
    def level(t):
        if not t:
            return 0
        r, x = divmod(t-1, 5)
        return r+(x+1 > CUT9[r])
    for seed, fast in ((A_DONOR,3), (B_DONOR,2)):
        for p, triples in zip((2,3), seed):
            for tr in triples:
                for x, y in zip((0,)+tr, tr):
                    steps = level(y)-level(x)
                    assert steps < p or steps == p and y-x <= 5*p-(p == fast)
        assert all(CUT9[r+fast] < CUT9[r] for r in range((6 if fast == 2 else 9)-fast))


def construct(g, w, a, b, k, e, fast):
    """IDs follow the A, B, X order. fast=2 or 3 selects the shortened period."""
    d, f = 2*g-(w if fast == 2 else 0), 3*g-(w if fast == 3 else 0)
    if min(w,k,e,d,f) < 1 or fast not in (2,3) or min(a,b) < 80*(k+w):
        raise ValueError("outside the sufficient multiplicity range")
    if a*f*e + b*d*e + k*d*f > d*f*e:
        raise ValueError("density exceeds one")

    seed = A_DONOR if fast == 3 else B_DONOR
    deficit = 6*g-3*a-2*b
    early = min(w,k) if deficit >= 3*k else 0
    na, nb = iter(range(a)), iter(range(a,a+b))
    rare = list(range(a+b,a+b+k))
    nx = iter(rare[early:])
    width = g-5*w
    calendar = [None]*(9*g)
    first_a = []
    for p, triples, labels in ((2,seed[0],na),(3,seed[1],nb)):
        for triple in triples:
            if triple == (1,2,3):
                first_a = list(islice(na, w-early))
                group = rare[:early]+first_a
            else:
                group = list(islice(labels, w))
            assert len(group) == w
            for t in triple:
                r, x = divmod(t-1, 5)
                start = r*g + x*w + (width if x+1 > CUT9[r] else 0)
                calendar[start:start+w] = group
    if early:
        calendar[:3*w] = rare[:early]*3 + first_a*3

    left = k-early
    if deficit >= 3*k:
        parts = [(3,left)] if left else []
    else:
        j, rem = divmod(deficit,k)
        parts = [(j,k-rem)]
        if rem:
            parts.append((j+1,rem))
    used = 0
    for j, copies in parts:
        h, word = SEEDS[j]
        ids = {"X":list(islice(nx,copies))}
        for label in sorted(set(word)-{"X"}):
            ids[label] = list(islice(na if label.islower() else nb,copies))
        for t, label in enumerate(word):
            r, x = divmod(t, h)
            start = r*g+CUT9[r]*w+used+x*copies
            calendar[start:start+copies] = ids[label]
        used += h*copies

    remain_a, remain_b = list(na), list(nb)
    full_a, ra = divmod(len(remain_a),2)
    full_b, rb = divmod(len(remain_b),3)
    lanes = [remain_a[2*i:2*i+2]*3 for i in range(full_a)]
    lanes += [remain_b[3*i:3*i+3]*3 for i in range(full_b)]
    if ra and rb == 1 and used+len(lanes)+2 > width:
        lanes.append([remain_a[-1],remain_b[-1]]*3)
    else:
        if ra:
            lanes.append([remain_a[-1]]*3)
        if rb:
            lanes.append(remain_b[-rb:]*3)
    assert used+len(lanes) <= width
    for i, lane in enumerate(lanes, used):
        for r, label in enumerate(lane):
            day = r*g+CUT9[r]*w+i
            assert calendar[day] is None
            calendar[day] = label
    if early:
        assert sorted(calendar[:3*k]) == sorted(rare*3)
        calendar[:3*k] = rare*3
    return [task for task in calendar if task is not None]


if __name__ == "__main__":
    audit_outer_seeds()
    checked = 0
    ranges = set()
    for fast in (2,3):
        for w,k in ((1,1),(1,5),(3,4),(4,1),(4,9),(8,2)):
            g = 240*(w+k)
            for deficit in sorted({1, max(1,k-1), k, max(1,2*k-1), 2*k, 3*k-1, 3*k, 5*k, 10*k+3*w}):
                a = g+((g-deficit)%2)
                b = (6*g-3*a-deficit)//2
                d, f = 2*g-(w if fast == 2 else 0), 3*g-(w if fast == 3 else 0)
                free = d*f-a*f-b*d
                if free <= 0:
                    continue
                e = (k*d*f+free-1)//free
                verify_schedule(3,[d]*a+[f]*b+[e]*k,construct(g,w,a,b,k,e,fast))
                ranges.add((fast,min(3,deficit//k)))
                checked += 1
            # Very low relative exceptional deadline, when w may exceed k.
            a = b = 80*(w+k)
            d, f = 2*g-(w if fast == 2 else 0), 3*g-(w if fast == 3 else 0)
            free = d*f-a*f-b*d
            e = (k*d*f+free-1)//free
            verify_schedule(3,[d]*a+[f]*b+[e]*k,construct(g,w,a,b,k,e,fast))
            checked += 1
    assert len(ranges) == 8
    for fast, a, b, e in ((2,166,350,1596), (3,201,298,239600)):
        g, w, k = 200, 1, 1
        d, f = 2*g-(fast == 2), 3*g-(fast == 3)
        assert a*f*e+b*d*e+d*f == d*f*e
        verify_schedule(3,[d]*a+[f]*b+[e],construct(g,w,a,b,k,e,fast))
        checked += 1
    print(f"Verified both nine-row seeds and {checked} combined schedules in all four ranges.")
