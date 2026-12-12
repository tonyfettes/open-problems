"""Nine-row 3-Visits schedules for two deadline bands and exceptional tasks."""
from collections import Counter, defaultdict
from fractions import Fraction
from random import Random

from check_prefix_subtrees import valid
from check_sparse_exact_two_three import SEEDS, audit_seeds
from check_two_three_frame import A_DONOR, B_DONOR, CUT, construct as band_word
from check_upper_deadline import two_period_word
from verify_theorems import verify_schedule


CUTS = CUT + (0, 0, 0)


def audit_outer():
    def before(day):
        if not day:
            return 0
        row, col = divmod(day-1, 5)
        return row + (col >= CUTS[row])
    for seed, donor in ((A_DONOR, 2), (B_DONOR, 3)):
        for p, triples in zip((2, 3), seed):
            for triple in triples:
                for x, y in zip((0,) + triple, triple):
                    step = before(y)-before(x)
                    assert step < p or step == p and y-x <= 5*p-(donor != p)
    for p in (2, 3):
        assert all(CUTS[r+p] < CUTS[r] for r in range(2*p))


def calendar(short, long, costs, scale, seed, donor, eligible):
    """Use the leading inner columns for the lowest cost first, copies in parallel."""
    a, b = len(short), len(long)
    groups = [list(range(a)), list(range(a, a+b))]
    others = set(eligible)
    groups[donor] = [t for t in groups[donor] if t in others] + [
        t for t in groups[donor] if t not in others]
    used = [0, 0]

    def take(kind, n):
        first = used[kind]
        used[kind] += n
        labels = groups[kind][first:used[kind]]
        if len(labels) != n:
            raise ValueError("too few ordinary jobs to fill templates")
        return labels

    outer = [[[] for _ in range(5)] for _ in range(9)]
    for kind, triples in enumerate(seed):
        for triple in triples:
            labels = take(kind, scale)
            if kind == donor and not all(t in others for t in labels):
                raise ValueError("too few eligible jobs")
            for day in triple:
                r, c = divmod(day-1, 5)
                outer[r][c] = labels

    inner = [[] for _ in range(9)]
    for cost, (width, pattern) in enumerate(SEEDS):
        ids = [a+b+i for i, value in enumerate(costs) if value == cost]
        if not ids:
            continue
        roles = {"X": ids}
        for letter in sorted(set(pattern) - {"X"}):
            roles[letter] = take(0 if letter.islower() else 1, len(ids))
        for r in range(9):
            for letter in pattern[r*width:(r+1)*width]:
                inner[r].extend(roles[letter])

    rest_a = groups[0][used[0]:]
    rest_b = groups[1][used[1]:]
    word = []
    for r, cut in enumerate(CUTS):
        for labels in outer[r][:cut]:
            word.extend(labels)
        word.extend(inner[r])
        if r < 6:
            word.extend(rest_a[r%2::2])
        word.extend(rest_b[r%3::3])
        for labels in outer[r][cut:]:
            word.extend(labels)
    return word


def uniform(d, f, a, b, k, e):
    maximum = max(3*d, 2*f)
    deficit = maximum-3*a-2*b
    if min(d, f, a, b, k, e) <= 0 or a*f*e + b*d*e + k*d*f > d*f*e:
        raise ValueError("expected a positive unit-density input")
    if e*3 <= min(d, f):
        return list(range(a+b, a+b+k))*3 + two_period_word([d-3*k]*a+[f-3*k]*b)
    scale = abs(3*d-2*f)+6
    donor = 0 if 3*d >= 2*f else 1
    costs = [3]*k
    if deficit < 3*k:
        low, remainder = divmod(deficit, k)
        costs = [low]*(k-remainder) + [low+1]*remainder
    word = calendar([d]*a, [f]*b, costs, scale, (A_DONOR,B_DONOR)[donor],
                    donor, range(a) if donor == 0 else range(a,a+b))
    if not valid([d]*a+[f]*b+[e]*k, word):
        raise ValueError("the template does not certify this smaller instance")
    return word


def heterogeneous(g, w, short, long, extra, extra_word=None):
    """The prefix branch uses an isolated word if round robin is insufficient."""
    a, b, k = len(short), len(long), len(extra)
    deadlines = short + long + extra
    if min(a,b,k,w,g) < 1 or min(deadlines) < 1:
        raise ValueError("expected positive periods, band width and cohort sizes")
    if any(abs(d-2*g) > w for d in short) or any(abs(d-3*g) > w for d in long):
        raise ValueError("invalid bands")
    if sum(Fraction(n,d) for d,n in Counter(deadlines).items()) > 1:
        raise ValueError("density exceeds one")
    total = 3*a+2*b
    upper = total+3*k
    gap = 30*(w+k+1)
    if min(extra) <= gap or upper <= 5*g:
        if extra_word is None:
            extra_word = list(range(k))*3
        if not valid(extra, extra_word):
            raise ValueError("a valid isolated schedule is required for the prefix")
        body, _ = band_word(g, w+3*k, [d-3*k for d in short], [d-3*k for d in long])
        word = [a+b+i for i in extra_word] + body
        if not valid(deadlines, word):
            raise ValueError("the prefix does not certify this smaller instance")
        return word, "prefix"
    costs = [min(3, upper//(d-gap)) for d in extra]
    value = total+sum(costs)
    scale = 5*(w+1)
    good_a = [i for i, d in enumerate(short) if 3*d >= value]
    good_b = [a+j for j, d in enumerate(long) if 2*d >= value]
    if len(good_a) >= 6*scale:
        seed, donor, eligible = A_DONOR, 0, good_a
    else:
        seed, donor, eligible = B_DONOR, 1, good_b
    word = calendar(short,long,costs,scale,seed,donor,eligible)
    if not valid(deadlines, word):
        raise ValueError("the template does not certify this smaller instance")
    return word, ("A","B")[donor]


def check():
    audit_outer()
    audit_seeds()
    rng = Random(261108)
    count = 0
    cases = set()
    for d, f in ((800,1199),(801,1200),(799,1200),(800,1201),(801,1202),(800,1200)):
        for k in (1,3,5,8):
            for target in range(1,3*k+4):
                maximum = max(3*d,2*f)
                a = d//2 + rng.randrange(-9,10)
                b = (maximum-target-3*a)//2
                room = d*f-a*f-b*d
                if room <= 0:
                    continue
                e = (k*d*f+room-1)//room
                word = uniform(d,f,a,b,k,e)
                verify_schedule(3, [d]*a+[f]*b+[e]*k, word)
                count += 1
                cases.add((3*d >= 2*f,min(3,(maximum-3*a-2*b)//k)))
    assert len(cases) == 8
    tested = defaultdict(int)
    for sign in (-1, 1):
        g,w=4800,4
        for alpha in range(2):
            for beta in range(3):
                for offset in (-9, -3, 0, 8):
                    short=[2*g+sign*(2+i%2) for i in range(g+alpha)]
                    long=[3*g-sign*(2+i%3) for i in range(3*g//2+beta+offset)]
                    extra=[g*5//3, 2*g+5, 3*g+23, 7*g]
                    load=sum((Fraction(len(range(j,len(short),2)),short[j]) for j in range(2)),Fraction())
                    load+=sum(Fraction(len(range(j,len(long),3)),long[j]) for j in range(3))
                    if load+sum(Fraction(1,e) for e in extra)>1:
                        continue
                    word,branch=heterogeneous(g,w,short,long,extra)
                    verify_schedule(3,short+long+extra,word)
                    tested[branch]+=1
    for d, f in ((8001,12000),(7999,12000)):
        for k in (1,6):
            a = d//2
            b = (max(3*d,2*f)-2*k-3*a)//2
            assert min(a,b) >= 200*(abs(3*d-2*f)+6+k)
            room = d*f-a*f-b*d
            e = (k*d*f+room-1)//room
            verify_schedule(3,[d]*a+[f]*b+[e]*k,uniform(d,f,a,b,k,e))
            count += 1
    g,w=3000,2
    short,long,extra=[5999]*800,[9001]*1500,[2,8,20]
    word,branch=heterogeneous(g,w,short,long,extra,[0,0,0,1,2,1,2,1,2])
    verify_schedule(3,short+long+extra,word)
    tested[branch]+=1
    assert set(tested)=={"prefix","A","B"}
    print("Both nine-row tables verified.", count, "uniform schedules.", dict(tested))


if __name__ == "__main__":
    check()
