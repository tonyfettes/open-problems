"""Check the exact-count, two-sided perturbation theorem. Requires the z3 CLI."""
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from random import Random
from subprocess import run

from check_upper_deadline import two_period_word
from second_minimum import construct_second_minimum
from verify_theorems import verify_schedule

# Real minus, zero, plus; virtual minus, zero, plus.
Q, Z, P, C, V, T = range(6)
NAMES = ('q', 'z', 'p', 'c', 'v', 't')


def counts(roles):
    return tuple(roles.count(i) for i in range(6))


def balance(pop):
    q, _, p, c, _, t = pop
    return 2 * (p - q) + t - c


def boundaries():
    """A boundary keeps concrete permutations so its word can be reconstructed."""
    left, right = {}, {}
    for size in (1, 2, 3):
        orders = list(permutations(range(size)))
        for roles in product(range(6), repeat=size):
            pop = counts(roles)
            for middle in orders:
                leading = next((j for j, i in enumerate(middle) if roles[i] < C), size)
                for final in orders:
                    rows = (orders[0], middle, final)
                    valid = True
                    for i, role in enumerate(roles):
                        b, c = middle.index(i), final.index(i)
                        shift = max(b - i, c - b) if role < C else c - i
                        if shift > role % 3 - 1:
                            valid = False
                            break
                    if not valid:
                        continue
                    if leading < size and (pop not in left or leading < left[pop][0]):
                        left[pop] = (leading, roles, rows)
                    bill = int(roles[middle[-1]] >= C)
                    if roles[-1] != Q and (pop not in right or bill < right[pop][0]):
                        right[pop] = (bill, roles, rows)
    return tuple(left.values()), tuple(right.values())


def chain_roles(guard, front, back):
    return [guard] + [P, Q] + [C] * (front + back)


@lru_cache(None)
def rules():
    left, right = boundaries()
    result = {}

    def record(parts):
        roles = []
        bill = 0
        scalable = False
        for side, part in parts:
            if side in ('L', 'R'):
                cost, types, _ = part
                bill += cost
                roles.extend(types)
            else:
                guard, front, back = part
                roles.extend(chain_roles(guard, front, back))
                bill += int(guard == T) + front if side == 'CL' else back
                scalable = True
        key = (counts(roles), scalable)
        if key not in result or bill < result[key][0]:
            result[key] = (bill, parts)

    for a, b in product(left, right):
        record((('L', a), ('R', b)))
    for guard, front, back in product((P, T), (0, 1), (0, 1)):
        if front and guard == T:
            continue
        chain = (guard, front, back)
        for b in right:
            record((('CL', chain), ('R', b)))
        if back:
            for a in left:
                record((('L', a), ('CR', chain)))
    return [(base, scalable, bill, parts)
            for (base, scalable), (bill, parts) in result.items()]


def choose_rule(pop, good):
    for base, scalable, bill, parts in rules():
        if bill > good or any(a < b for a, b in zip(pop, base)):
            continue
        q, _, p, _, _, _ = rem = tuple(a - b for a, b in zip(pop, base))
        net = balance(rem)
        if net > 0 or (net == 0 and (scalable or p > q or not p or not q)):
            return parts
    raise AssertionError(('no applicable rule', pop, good))


def alternating(guard, donors, shorts, front, back):
    """front and back are empty lists or one virtual-minus identifier each."""
    first = [guard] + front
    second = front + [guard]
    third = front.copy()
    predecessor = guard
    for donor, short in zip(donors, shorts):
        first.extend([donor, short])
        second.extend([short, donor])
        third.extend([short, predecessor])
        predecessor = donor
    return first + back, second + back, third + back + [predecessor]


def interior(pool):
    blocks = []
    while pool[C] and pool[T]:
        x, y = pool[T].pop(), pool[C].pop()
        blocks.append(([x, y], [x, y], [y, x]))
    pairs = min(len(pool[P]), len(pool[Q]))
    if pairs:
        guard_is_real = len(pool[P]) > len(pool[Q])
        guard = pool[P if guard_is_real else T].pop()
        donors = [pool[P].pop() for _ in range(pairs)]
        shorts = [pool[Q].pop() for _ in range(pairs)]
        extra = max(0, len(pool[C]) - 2 * len(pool[P])) if guard_is_real else 0
        assert extra <= 2
        front = [pool[C].pop()] if extra == 2 else []
        back = [pool[C].pop()] if extra else []
        blocks.append(alternating(guard, donors, shorts, front, back))
    for short in pool[Q]:
        x, y = pool[T].pop(), pool[T].pop()
        blocks.append(([x, y, short], [x, short, y], [short, x, y]))
    for donor in pool[P]:
        negative = [pool[C].pop() for _ in range(min(2, len(pool[C])))]
        if negative:
            blocks.append(([donor] + negative, [negative[0], donor] + negative[1:],
                           negative + [donor]))
        else:
            blocks.append(([donor], [donor], [donor]))
    assert not pool[C]
    fixed = pool[Z] + pool[V] + pool[T]
    blocks.append((fixed, fixed, fixed))
    return blocks


def rule_rows(pool, parts):
    pools = [items.copy() for items in pool]
    ends = []
    chain = None
    for side, part in parts:
        if side in ('L', 'R'):
            _, roles, rows = part
            jobs = [pools[role].pop() for role in roles]
            ends.append([[jobs[i] for i in row] for row in rows])
        else:
            guard, front, back = part
            chain = (pools[guard].pop(), [pools[C].pop()] if front else [],
                     [pools[C].pop()] if back else [])
            chain_location = len(ends)
            ends.append(None)
    if chain is not None:
        paired = min(len(pools[P]), len(pools[Q]))
        assert paired > 0
        donors = [pools[P].pop() for _ in range(paired)]
        shorts = [pools[Q].pop() for _ in range(paired)]
        ends[chain_location] = alternating(chain[0], donors, shorts, chain[1], chain[2])
    blocks = [ends[0]] + interior(pools) + [ends[1]]
    return [[i for block in blocks for i in block[row]] for row in range(3)]


def word(g, short, long):
    m = len(short)
    r = g - m
    assert len(long) == 2 * r
    d = short + long
    if m < 2 or r == 0:
        return construct_second_minimum(d)
    if len(set(d)) <= 2:
        return two_period_word(d)
    if min(short) >= g and min(long) >= 2 * g:
        return two_period_word([g] * m + [2 * g] * (2 * r))

    ordered = sorted(range(m, len(d)), key=d.__getitem__)
    b, a = ordered[:r], ordered[r:]
    pool = [[i for i in range(m) if d[i] == g + s] for s in (-1, 0, 1)]
    pool += [[i for i in a if d[i] == 2 * g + s] for s in (-1, 0, 1)]
    q, z, p, _, _, _ = pop = tuple(map(len, pool))
    if (r == 1 and not z and p == q + 1 and d[b[0]] == 2 * g - 1
            and d[a[0]] == 2 * g + 1):
        # The final actual plus is fixed. The virtual plus pays the last step
        # on the right of the alternating chain.
        donors, shorts = pool[P], pool[Q]
        first = [donors[0]]
        second = [donors[0]]
        third = []
        for i, job in enumerate(shorts):
            payer = donors[i + 1] if i + 1 < q else a[0]
            first.extend([payer, job])
            second.extend([job, payer])
            third.extend([job, donors[i]])
        rows = (first + [donors[-1]], second + [donors[-1]], third + a + [donors[-1]])
    else:
        good = sum(d[i] >= 2 * g for i in b)
        rows = rule_rows(pool, choose_rule(pop, good))

    middle = rows[1].copy()
    leading = next(j for j, i in enumerate(middle) if i < m)
    slots = [j for j, i in enumerate(middle) if i >= m]
    priority = sorted(slots, key=lambda j: not (j < leading or j == g - 1))
    for j, job in zip(priority, reversed(b)):
        middle[j] = job
    b_order = [middle[j] for j in slots]
    a_order = [i for i in rows[2] if i >= m]
    return rows[0] + middle + rows[2] + b_order + a_order + b_order


def smt_cover():
    rows = ['(set-logic QF_LIA)']
    def define(name, term):
        rows.append(f'(define-fun {name} () Int {term})')
    def assume(condition):
        rows.append(f'(assert {condition})')
    for name in ('q', 'z', 'p', 'low', 'mid', 'high', 'r'):
        rows.append(f'(declare-const {name} Int)')
        assume(f'(>= {name} 0)')
    define('m', '(+ q z p)')
    define('g', '(+ m r)')
    define('c', '(ite (> low r) (- low r) 0)')
    define('t', '(ite (< high r) high r)')
    define('v', '(- r c t)')
    define('b', '(ite (> r low) (- r low) 0)')
    define('net', '(+ (* 2 (- p q)) (- t c))')
    define('energy', '(+ (* 4 (- p q)) (- high low))')
    assume('(= (+ low mid high) (* 2 r))')
    assume('(and (>= g 10) (>= m 2) (>= r 1) (>= energy 1))')
    for e in range(1, 5):
        assume(f'(=> (= energy {e}) (>= (* {2 * e} (+ g 1)) (+ (* 8 (+ q p)) low high)))')
    def uniform(x, y, z):
        return f'(or (= (+ {x} {y}) 0) (= (+ {x} {z}) 0) (= (+ {y} {z}) 0))'
    assume(f'(not (and {uniform("q", "z", "p")} {uniform("low", "mid", "high")}))')
    assume('(or (> q 0) (> low 0))')
    assume('(not (and (= r 1) (= p (+ q 1)) (= z 0) (= low 1) (= high 1)))')
    for base, scalable, bill, _ in rules():
        cond = [f'(>= {x} {u})' for x, u in zip(NAMES, base) if u]
        cond.append(f'(>= b {bill})')
        threshold = balance(base)
        if scalable:
            cond.append(f'(>= net {threshold})')
        else:
            u = base[P] - base[Q]
            extra = f'(or (> (- p q) {u}) (= p {base[P]}) (= q {base[Q]}))'
            cond.append(f'(or (> net {threshold}) (and (= net {threshold}) {extra}))')
        assume('(not (and ' + ' '.join(cond) + '))')
    output = run(['z3', '-in'], input='\n'.join(rows + ['(check-sat)']),
                 capture_output=True, text=True, check=True)
    assert output.stdout.strip() == 'unsat', output
    print(f"All multiplicities for g >= 10 covered ({len(rules())} boundary rules, Z3 unsat).")


def check():
    smt_cover()
    count = 0
    for g in range(1, 11):
        for m in range(g + 1):
            r = g - m
            for q in range((m if g > 1 else 0) + 1):
                for p in range(m - q + 1):
                    short = [g - 1] * q + [g] * (m - q - p) + [g + 1] * p
                    load = sum(Fraction(1, d) for d in short)
                    for low in range(2 * r + 1):
                        for high in range(2 * r - low + 1):
                            mid = 2 * r - low - high
                            if (load + Fraction(low, 2 * g - 1) + Fraction(mid, 2 * g)
                                    + Fraction(high, 2 * g + 1) > 1):
                                continue
                            long = [2 * g + 1] * high + [2 * g - 1] * low + [2 * g] * mid
                            verify_schedule(3, short + long, word(g, short, long))
                            count += 1
    rng = Random(42)
    large = 0
    for _ in range(1500):
        g = rng.randint(11, 220)
        m = rng.randint(1, g - 1)
        r = g - m
        q = rng.randint(0, m)
        p = rng.randint(0, m - q)
        low = rng.randint(0, 2 * r)
        high = rng.randint(0, 2 * r - low)
        short = [g - 1] * q + [g] * (m - q - p) + [g + 1] * p
        long = [2 * g + 1] * high + [2 * g] * (2 * r - low - high) + [2 * g - 1] * low
        if sum(Fraction(1, d) for d in short + long) <= 1:
            rng.shuffle(short)
            rng.shuffle(long)
            verify_schedule(3, short + long, word(g, short, long))
            large += 1
    print(f"Verified {count} exhaustive and {large} larger schedules.")


if __name__ == '__main__':
    check()
