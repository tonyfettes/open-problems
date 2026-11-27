"""Absorb k identical rare tasks when the larger common deadline is near three times the smaller."""
from collections import defaultdict

from verify_theorems import verify_schedule


def construct(d, f, a, b, k, e):
    """Schedule [d]*a + [f]*b + [e]*k."""
    w = abs(f-3*d)
    if min(d, f, k, e) < 1 or min(a,b) < 20*(k+w):
        raise ValueError("outside the sufficient multiplicity bound")
    if a*f*e+b*d*e+k*d*f > d*f*e:
        raise ValueError("density exceeds one")

    horizon = max(3*d, f)
    postponed = horizon-f
    capacity = horizon-3*a-b
    late_dates = {}
    for i in range(postponed):
        first = d-postponed+1+i
        for j in range(3):
            late_dates[first+j*d] = i

    if capacity >= 3*k:
        counts = [(3,k)]
    else:
        j, rem = divmod(capacity, k)
        counts = [(j,k-rem)]
        if rem:
            counts.append((j+1,rem))
    next_rare = a+b
    after = defaultdict(list)
    for cost, count in counts:
        jobs = list(range(next_rare, next_rare+count))
        next_rare += count
        if cost == 3:
            after[0].extend(jobs*3)
            continue
        denominator = cost+1
        for r in range(1,4):
            anchor = (r*horizon + denominator-1)//denominator
            after[anchor].extend(jobs)
    assert next_rare == a+b+k
    for t, jobs in after.items():
        for day, task in enumerate(jobs, t+1):
            assert day not in late_dates
            late_dates[day] = task

    regular = list(range(postponed, a))*3 + list(range(a, a+b))*3
    word = []
    previous = cursor = 0
    for day, task in sorted(late_dates.items()):
        take = min(day-previous-1, len(regular)-cursor)
        word.extend(regular[cursor:cursor+take])
        cursor += take
        word.append(task)
        previous = day
    word.extend(regular[cursor:])
    return word


if __name__ == "__main__":
    checked = 0
    covered = set()
    for k, w in ((1,0), (1,2), (2,1), (5,2), (9,3), (2,9), (11,0)):
        for drift in sorted({-w, w}):
            d = 160*(w+k)
            f = 3*d+drift
            a = d//2
            for cap in sorted({1,max(1,k-1),k,2*k-1,2*k,3*k-1,3*k,4*k,15*k}):
                b = max(f,3*d)-3*a-cap
                free = d*f-a*f-b*d
                if free <= 0:
                    continue
                e = (k*d*f+free-1)//free
                verify_schedule(3,[d]*a+[f]*b+[e]*k,construct(d,f,a,b,k,e))
                checked += 1
                covered.add(((drift>0)-(drift<0), min(3,cap//k)))
            # Rare deadline near k; all its jobs must start very early.
            a = b = 20*(w+k)
            free = d*f-a*f-b*d
            e = (k*d*f+free-1)//free
            verify_schedule(3,[d]*a+[f]*b+[e]*k,construct(d,f,a,b,k,e))
            checked += 1
    assert len(covered) == 12
    for d, f, a, b, k, e in ((80,239,40,119,1,478),
                              (80,240,20,178,1,120),
                              (80,241,40,120,1,482)):
        assert a*f*e+b*d*e+k*d*f == d*f*e
        verify_schedule(3,[d]*a+[f]*b+[e]*k,construct(d,f,a,b,k,e))
        checked += 1
    print(f"Verified {checked} words across all capacity bands and all three drift signs.")
