"""Large-cohort part of the exact 2g, 3g-1, e theorem, with only six jobs per cohort."""
from check_two_three_frame import A_DONOR, CUT
from check_upper_deadline import two_period_word
from verify_theorems import verify_schedule


def construct(g, a, b, e):
    d, f = 2*g, 3*g-1
    if min(a,b) < 6 or g < 5 or e < 1 or a*f*e+b*d*e+d*f > d*f*e:
        raise ValueError("expected the dense-cohort case at density at most one")
    deficit = 6*g-3*a-2*b
    x = a+b
    if deficit == 1:
        return two_period_word([d]*a+[f]*b) + [x]*3

    short, long = list(range(a)), list(range(a,a+b))
    if deficit == 2:
        long.append(x)
    calendar = [None]*(9*g)
    cuts = CUT + (0,0,0)
    for triples, labels in zip(A_DONOR, (short,long)):
        for triple in triples:
            label = x if triple == (1,2,3) and deficit >= 3 else labels.pop()
            for t in triple:
                r, c = divmod(t-1, 5)
                after = c >= cuts[r]
                day = r*g+c+(g-5 if after else 0)
                assert calendar[day] is None
                calendar[day] = label

    pairs, odd = divmod(len(short),2)
    triples, rem = divmod(len(long),3)
    lanes = [short[2*i:2*i+2]*3 for i in range(pairs)]
    lanes.extend(long[3*i:3*i+3]*3 for i in range(triples))
    if odd and rem == 1 and len(lanes)+2 > g-5:
        lanes.append([short[-1],long[-1]]*3)
    else:
        if odd:
            lanes.append(short[-1:]*3)
        if rem:
            lanes.append(long[-rem:]*3)
    assert len(lanes) <= g-5
    for column, lane in enumerate(lanes):
        for r, label in enumerate(lane):
            day = r*g+cuts[r]+column
            assert calendar[day] is None
            calendar[day] = label
    return [t for t in calendar if t is not None]


if __name__ == "__main__":
    count = 0
    branches = set()
    for g in range(5,28):
        d,f = 2*g,3*g-1
        for a in range(6,d):
            for b in range(6,f):
                free = d*f-a*f-b*d
                if free <= 0:
                    continue
                e = (d*f+free-1)//free
                branches.add(min(3,6*g-3*a-2*b))
                verify_schedule(3,[d]*a+[f]*b+[e],construct(g,a,b,e))
                count += 1
    assert branches == {1,2,3}
    print("Verified",count,"dense-cohort boundary schedules.")
