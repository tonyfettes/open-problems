"""Exact arithmetic regressions for the shortened coverage witness recursions.

These check the new scalar/recurrence estimates, not QE or integer lifting.
"""
from fractions import Fraction as F
from random import Random


def binary(weights, delta):
    tau = delta * delta / 100
    a = [2 / (2 + g) for g in weights]
    S = sum(weights)
    assert all(0 < g < 1 for g in weights)
    witnesses = [i for i, x in enumerate(a) if 7 * F(1, 8) <= x <= 1 - delta]
    assert any(abs(a[i] - a[j]) >= delta for i in witnesses for j in witnesses)
    if S <= 1 + tau:
        length = F(0)
        for x, g in sorted(zip(a, weights)):
            length += x * g
            assert length <= x - delta * delta
        assert S - length >= 2 * delta * delta
        return 'low'
    r = int(S - tau)
    assert 1 <= r <= len(weights)
    remaining = sorted(weights, reverse=True)[r:]
    if not remaining:
        return 'empty'
    D = max(remaining)
    if D <= F(1, 2):
        assert (S + (2*r-1)*D)/(3*r) <= 1 - delta/(6*r)
        branch = 'small'
    else:
        # Every witness has weight <= 2/7, below the roots and D.
        assert all(weights[i] <= F(2, 7) < D for i in witnesses)
        assert S >= (r+1)*D + 2*delta
        assert D <= 1 - (2*delta-tau)/(r+1)
        branch = 'large'
    loads = [F(0)] * (3*r)
    for g in remaining:
        i = min(range(len(loads)), key=loads.__getitem__)
        loads[i] += g
    assert max(loads) <= (S + (2*r-1)*D)/(3*r)
    assert max(loads) <= 1 - delta/(6*r)
    return branch


def carries(periods, seed, C, e):
    lower = 1 - F(1, 8*(C+2))
    assert periods and lower <= periods[0] <= periods[-1] < 1
    assert periods == sorted(periods) and 0 <= seed < periods[0]
    assert 0 <= e <= F(1, 16*(C+2))
    mass = sum(1-a for a in periods)
    assert mass <= C+e
    x = seed
    phases, excess = [], []
    for a in periods:
        t = (1+x)//a
        x = 1+x-t*a
        assert 0 <= x < a
        phases.append(x)
        excess.append(t-1)
    spent = sum(k*a for k, a in zip(excess, periods))
    assert spent == seed-x+mass
    assert lower*sum(excess) <= spent < C+1+e
    assert C+1+e < (C+2)*lower
    assert sum(excess) <= C+1
    return phases, excess


def check_single(C, rng):
    # Near-unit equal-period sequence can attain C+1 carries.
    m = 32*(C+2)
    a = 1-F(1,m)
    _, excess = carries([a]*(C*m), a-F(1,2*m), C, F(0))
    assert sum(excess) == C+1
    # C+3 geometrically separated near-unit witness periods, with repeated
    # intervening links. Every seed must leave a carry-free witness interval.
    defects = [F(1, 32*(C+2)*4**j) for j in range(C+3)]
    delta = defects[-1]/4
    periods, indices = [], []
    for b in defects:
        indices.append(len(periods))
        periods.extend([1-b]*rng.randint(1, 20))
    for _ in range(20):
        seed = periods[0]*F(rng.randrange(100),100)
        phases, excess = carries(periods, seed, C, F(0))
        free = [(l,r) for l,r in zip(indices,indices[1:]) if not any(excess[l:r])]
        assert free
        l,r = free[0]
        assert all(phases[i] >= delta for i in range(l,r))
        assert sum(phases[i]*(1/periods[i]-1/periods[i+1])
                   for i in range(l,r)) >= delta*delta


def main():
    rng = Random(83179)
    counts = {k: 0 for k in ('low', 'small', 'large', 'empty')}
    for _ in range(3000):
        delta = F(rng.randint(1, 12), 256)
        a = [1-delta,1-2*delta]
        weights = [2/x-2 for x in a]
        weights += [F(rng.randrange(1,100),100) for _ in range(rng.randrange(18))]
        counts[binary(weights,delta)] += 1
    # Force D>1/2 with only two witnesses, and an all-small rooted case.
    for extra in ([F(9,10)]*3, [F(2,5)]*4):
        delta = F(1,64)
        weights = [2/(1-delta)-2, 2/(1-2*delta)-2]+extra
        counts[binary(weights,delta)] += 1
    assert all(counts[k] for k in ('low','small','large'))
    for C in range(1,9):
        check_single(C,rng)
    for C in [*range(1,100), 10**1930]:
        j0, power = 0, 1
        while power < 16*(C+2):
            j0 += 1
            power *= 4
        assert C+2 < 6*C+20
        assert j0+2*C+4 < 101*C+303
    print('binary allocation regressions:', counts)
    print('single-band: 8 tight carry counts, 160 witness/seed checks')
    print('recursion counts checked through the entry cap 10^1930')


if __name__ == '__main__':
    main()
