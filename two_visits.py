"""Unit-density 2-Visits with three distinct deadlines. Python 3.10+."""
import argparse
import itertools
import math
import re
import random
import shutil
import subprocess
from bisect import bisect_left
from collections import Counter


def valid(deadlines, word):
    if len(word) != 2 * len(deadlines):
        return False
    days = [[] for _ in deadlines]
    for day, task in enumerate(word, 1):
        if not 0 <= task < len(days):
            return False
        days[task].append(day)
    return all(len(v) == 2 and v[0] <= d and v[1] - v[0] <= d
               for v, d in zip(days, deadlines))


def pair_class(days, d):
    """Return pairs for a sorted list of days taken by one deadline class."""
    early = [t for t in days if t <= d]
    late = days[len(early):]
    spare = len(early) - len(late)
    if spare < 0 or spare % 2:
        return None
    pairs = list(zip(early[:spare:2], early[1:spare:2]))
    for p, q in zip(early[spare:], late):
        if q - p > d:
            return None
        pairs.append((p, q))
    return pairs


def canonical_days(ds):
    """Return the anchor and free dates for deadlines in increasing order."""
    n = len(ds)
    anchor = [0] * n
    last = 2*n + 1
    for i in reversed(range(n)):
        last = min(ds[i], last - 1)
        anchor[i] = last
    if last < 1:
        return None
    free = sorted(set(range(1, 2*n + 1)).difference(anchor))
    return anchor, free


def anchor_schedule(ds, rematch):
    days = canonical_days(ds)
    if days is None:
        return None
    anchor, free = days
    n = len(ds)
    word = [-1] * (2*n)
    for i, (d, day) in enumerate(zip(ds, free)):
        j = bisect_left(anchor, day - d) if rematch else 0
        if j == len(anchor) or anchor[j] > d or day - anchor[j] > d:
            return None
        word[day-1] = i
        word[anchor.pop(j)-1] = i
    return word


def class_clock_schedule(periods, counts):
    # Class k emits 2*m events at multiples of d/m on a common integer clock.
    events = []
    offset = 0
    scale = counts[0] * counts[1] * counts[2]
    for d, m in zip(periods, counts):
        step = d * (scale // m)
        events.extend((k*step, offset + (k-1) % m) for k in range(1, 2*m+1))
        offset += m
    return [task for _, task in sorted(events)]


def exact_schedule(periods, counts):
    """Exact SMT over prefix counts. UNSAT and solver failures are distinct."""
    if not shutil.which("z3"):
        raise RuntimeError("This instance needs the z3 executable on PATH")
    size = 2 * sum(counts)
    constraints = ["(set-logic QF_LIA)"]
    names = []
    for i, (d, m) in enumerate(zip(periods, counts)):
        def f(t):
            return f"f_{i}_{min(t, size)}"
        for t in range(size+1):
            name = f(t)
            names.append(name)
            constraints.append(f"(declare-const {name} Int)")
            if t:
                constraints.append(f"(assert (<= {f(t-1)} {name} (+ {f(t-1)} 1)))")
        constraints.extend([f"(assert (= {f(0)} 0))",
                            f"(assert (= {f(size)} {2*m}))"])
        for s in range(min(d, size)+1):
            constraints.append(f"(assert (<= (- {2*m} {f(d+s)}) (- {f(d)} {f(s)})))")
    for t in range(1, size+1):
        total = " ".join(f"f_{i}_{t}" for i in range(len(counts)))
        constraints.append(f"(assert (= (+ {total}) {t}))")
    query = "\n".join(constraints) + "\n(check-sat)\n"
    # A separate model request keeps true UNSAT distinct from a model error.
    def solve(command):
        return subprocess.run(["z3", "-in"], input=command, text=True,
                              capture_output=True, check=True).stdout.strip()
    status = solve(query)
    if status == "unsat":
        return None
    if status != "sat":
        raise RuntimeError(f"unexpected solver status {status!r}")
    output = solve(query + "(get-value (" + " ".join(names) + "))\n")
    vals = dict((n, int(v)) for n, v in re.findall(r"\((f_\d+_\d+) (\d+)\)", output))
    word = [-1] * size
    offset = 0
    for i, (d, m) in enumerate(zip(periods, counts)):
        days = [t for t in range(1, size+1) if vals[f"f_{i}_{t}"] > vals[f"f_{i}_{t-1}"]]
        pairs = pair_class(days, d)
        if pairs is None or len(pairs) != m:
            raise RuntimeError("invalid color assignment in solver model")
        for j, (p, q) in enumerate(pairs, offset):
            word[p-1] = word[q-1] = j
        offset += m
    return word


def frontier(a):
    """All nontrivial cases for given shortest deadline, after the two lemmas."""
    for b in range(a+1, 2*a):
        for x in range(1, a):
            for y in range(1, b):
                used = x*b + y*a
                remaining = a*b - used
                if remaining <= 0:
                    break
                # z/(1-u) < 2(x+y)+z, so z*u < 2(x+y)(1-u).
                zmax = (2*(x+y)*remaining - 1) // used
                for z in range(1, zmax+1):
                    c = max(b+1, (z*a*b + remaining-1)//remaining)
                    if c < 2*(x+y)+z:
                        yield (a, b, c), (x, y, z)


def repair_schedule(ds, initial):
    """Repair a clock schedule by swapping visit days of a late task."""
    rng = random.Random(0)  # Reproducible tie-breaking among equal-cost swaps.
    word = initial.copy()
    pos = [[] for _ in ds]
    for day, task in enumerate(word, 1):
        pos[task].append(day)

    def cost(i, p, q):
        if q < p:
            p, q = q, p
        return max(0, p-ds[i]) + max(0, q-p-ds[i])

    scores = [cost(i, *days) for i, days in enumerate(pos)]
    for _ in range(4*len(ds)):
        late = [i for i, score in enumerate(scores) if score]
        if not late:
            return word
        i = rng.choice(late)
        choices = []
        best = None
        for day, keep in (pos[i], pos[i][::-1]):
            for target, j in enumerate(word, 1):
                if i == j:
                    continue
                stay = sum(pos[j])-target
                v, w = cost(i, target, keep), cost(j, day, stay)
                delta = v+w-scores[i]-scores[j]
                if best is None or delta < best:
                    best = delta
                    choices.clear()
                if delta == best:
                    choices.append((day, target, j, keep, stay, v, w))
        if not choices:
            break
        day, target, j, keep, stay, score_i, score_j = rng.choice(choices)
        scores[i], scores[j] = score_i, score_j
        word[day-1], word[target-1] = j, i
        pos[i], pos[j] = [target, keep], [day, stay]
    return word if not any(scores) else None


def find_witness(periods, counts, *, repair=False):
    ds = [d for d, m in zip(periods, counts) for _ in range(m)]
    for method, rematch in (("ordered", False), ("rematched", True)):
        word = anchor_schedule(ds, rematch)
        if word is not None:
            break
    else:
        method = "clock"
        word = class_clock_schedule(periods, counts)
        if not valid(ds, word):
            word = repair_schedule(ds, word) if repair else None
            method = "repaired clock"
            if word is None:
                method = "exact"
                word = exact_schedule(periods, counts)
    if word is None:
        raise RuntimeError(f"unschedulable candidate: {periods}, {counts}")
    if not valid(ds, word):
        raise RuntimeError(f"bad {method} witness: {periods}, {counts}")
    return method


def bounded_search(limit):
    stats = Counter()
    per_deadline = []
    max_tasks = 0
    for a in range(1, limit+1):
        checked = 0
        for periods, counts in frontier(a):
            method = find_witness(periods, counts)
            stats[method] += 1
            checked += 1
            max_tasks = max(max_tasks, sum(counts))
        per_deadline.append(checked)
        print(f"a={a}  witnesses={checked}", flush=True)
    print(f"total={sum(per_deadline)} max_tasks={max_tasks} methods={dict(stats)}")


def general_frontier(n):
    """Reduce arbitrary deadlines at n tasks using induction on n and monotonicity."""
    if n < 2:
        return
    upper = 2*n-2
    scale = math.lcm(*range(1, upper+1))
    def extend(prefix, start, budget):
        left = n - len(prefix)
        if left == 1:
            if budget > 0:
                last = max(start, (scale+budget-1)//budget)
                if last <= upper:
                    yield prefix + (last,)
            return
        # The remaining left-1 tasks cost at least 1/upper each.
        rest = budget - (left-1)*(scale//upper)
        if rest <= 0:
            return
        start = max(start, (scale+rest-1)//rest)
        for d in range(start, upper+1):
            yield from extend(prefix+(d,), d, budget-scale//d)
    yield from extend((), 1, scale)


def general_search(limit):
    for n in range(1, limit+1):
        stats = Counter()
        for ds in general_frontier(n):
            word = anchor_schedule(ds, False)
            method = "ordered"
            if word is None:
                word = anchor_schedule(ds, True)
                method = "rematched"
            if word is None:
                groups = Counter(ds)
                word = exact_schedule(tuple(groups), tuple(groups.values()))
                method = "exact"
            if word is None or not valid(ds, word):
                raise RuntimeError(f"general search needs investigation: {ds}")
            stats[method] += 1
        print(f"n={n}  witnesses={sum(stats.values())}  methods={dict(stats)}", flush=True)


def near_uniform_schedule(ds):
    """Construct two permutations when min(ds) >= n-1 and density <= 1."""
    n = len(ds)
    short = [i for i, d in enumerate(ds) if d == n-1]
    others = [i for i, d in enumerate(ds) if d >= n]
    if len(short) + len(others) != n:
        return None
    if not short:
        return list(range(n)) * 2
    if not others:
        return None
    reserve = min(others, key=lambda i: ds[i])
    first, second = [], []
    for i in others:
        if i != reserve:
            count = min(len(short), ds[i]-n)
            block = short[:count]
            del short[:count]
            first.extend([i, *block])
            second.extend([*block, i])
    if short:
        return None
    return first + [reserve] + second + [reserve]


def target_cases(den):
    """Threshold (den-1)/den. Yield candidates left after the balanced split."""
    num = den-1
    for b in range(3, den):
        for a in range(b//2+1, b):
            for x in range(1, a):
                speed = a-x
                B = b*speed//a
                error = a-math.gcd(a,x)
                for y in range(1, b):
                    rest = num*a*b - den*(x*b+y*a)
                    if rest <= 0:
                        break
                    # C=floor(c*speed/a) >= c*lower / (a*(b+1)).
                    lower = speed*(b+1)-error
                    if B and lower>0 and rest*(b+1)*B <= (B-y)*den*b*lower:
                        continue
                    zmax = (2*(x+y)*rest - 1)//(den*a*b-rest)
                    for z in range(1, zmax+1):
                        c = max(b+1, (z*den*a*b+rest-1)//rest)
                        if c >= 2*(x+y)+z:
                            continue
                        C = c*speed//a
                        if B*C and y*C + z*B <= B*C:
                            continue
                        yield (a,b,c), (x,y,z)


def target_search(den):
    stats = Counter()
    previous_b = 0
    for periods, counts in target_cases(den):
        a, b, c = periods
        if b//10 > previous_b//10:
            print(f"verified middle deadlines below {b}", flush=True)
        previous_b = b
        x, y, z = counts
        if a >= x+y+z-1:
            stats["near uniform"] += 1
        elif (x+y)*c+z*a <= a*c or x*b+(y+z)*a <= a*b:
            stats["two deadlines by tightening"] += 1
        else:
            stats[find_witness(periods, counts, repair=True)] += 1
    print(f"density <= {den-1}/{den}  representatives={sum(stats.values())}  {dict(stats)}")


def check_target_frontier():
    for den in range(3, 15):
        expected = set()
        for b in range(3, den):
            for a in range(2, b):
                if b >= 2*a:
                    continue
                for x in range(1, a):
                    for y in range(1, b):
                        for z in range(1, 2*b+1):
                            budget = (den-1)*a*b-den*(x*b+y*a)
                            if budget <= 0:
                                continue
                            c = max(b+1, (den*z*a*b+budget-1)//budget)
                            if c >= 2*(x+y)+z:
                                continue
                            B, C = b*(a-x)//a, c*(a-x)//a
                            if not B*C or y*C+z*B > B*C:
                                expected.add(((a,b,c), (x,y,z)))
        if set(target_cases(den)) != expected:
            raise RuntimeError(("density representatives", den))


def check_frontier():
    # Independent brute force over small bounded boxes; no algebraic bounds on x,y,z.
    for a in range(1, 8):
        got = set(frontier(a))
        expected = set()
        for b in range(a+1, 2*a):
            cap = 2*b  # z < 2(x+y)/u <= 2b.
            for x in range(1, a+1):
                for y in range(1, b+1):
                    for z in range(1, cap+1):
                        for c in range(b+1, 2*(x+y)+z):
                            if x*b*c + y*a*c + z*a*b <= a*b*c:
                                expected.add(((a,b,c), (x,y,z)))
                                break
        if expected != got:
            raise RuntimeError(("representatives", a))


def all_pairings(days, d):
    if not days:
        return True
    p, *rest = days
    return p <= d and any(q-p <= d and all_pairings(rest[:i]+rest[i+1:], d)
                          for i, q in enumerate(rest))


def self_test():
    # Validate the one-color criterion against arbitrary pairings, even for
    # odd cardinalities and assignments that have no feasible decomposition.
    for mask in range(1 << 10):
        days = [t+1 for t in range(10) if mask & (1 << t)]
        for d in range(1, 12):
            match = pair_class(days, d) is not None
            if match != all_pairings(days, d):
                raise RuntimeError((days, d))
            prefix_ok = all(sum(t > d+s for t in days) <= sum(s < t <= d for t in days)
                            for s in range(d+1))
            if match != (len(days) % 2 == 0 and prefix_ok):
                raise RuntimeError(("prefix", days, d))
    # Cross-check the full SMT model against brute-force words on both sides.
    for ds in itertools.combinations_with_replacement(range(1, 7), 3):
        groups = Counter(ds)
        word = exact_schedule(tuple(groups), tuple(groups.values()))
        brute = any(valid(ds, w) for w in set(itertools.permutations((0,0,1,1,2,2))))
        if (word is not None) != brute or (word is not None and not valid(ds, word)):
            raise RuntimeError(("SMT", ds))
    ds = (5, 7, 7, 8, 8, 8, 8)
    initial = class_clock_schedule((5, 7, 8), (1, 2, 4))
    for i, j in itertools.combinations(range(len(initial)), 2):
        swapped = initial.copy()
        swapped[i], swapped[j] = swapped[j], swapped[i]
        if valid(ds, swapped):
            raise RuntimeError("unexpected single-swap repair")
    swapped = initial.copy()
    for i, j in ((0, 9), (7, 8)):
        swapped[i], swapped[j] = swapped[j], swapped[i]
    if not valid(ds, swapped) or not valid(ds, repair_schedule(ds, initial) or []):
        raise RuntimeError("two-swap example")
    check_frontier()
    check_target_frontier()
    for n in range(2, 9):
        for ds in itertools.combinations_with_replacement(range(n-1, 2*n+1), n):
            scale = math.lcm(*ds)
            if sum(scale//d for d in ds) <= scale:
                if not valid(ds, near_uniform_schedule(ds) or []):
                    raise RuntimeError(("near uniform", ds))
    print("passed: 11264 one-class cases, 56 SMT instances, frontier and near-uniform checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-a", type=int, default=12)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--denominator", type=int, help="check density <= (D-1)/D for three deadlines")
    parser.add_argument("--general-n", type=int, help="allow any number of deadlines, up to N tasks")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.denominator is not None:
        if args.denominator < 2:
            parser.error("--denominator must be at least two")
        target_search(args.denominator)
    elif args.general_n is not None:
        if args.general_n < 1:
            parser.error("--general-n must be positive")
        general_search(args.general_n)
    else:
        if args.max_a < 1:
            parser.error("--max-a must be positive")
        bounded_search(args.max_a)
