#!/usr/bin/env python3
"""Construct schedules and audit the case split in three_classes.md.

Use construct(A,x,B,y,C,z) for A<B<C, positive counts x,y,z and density
at most one. Returns (word, branch). IDs run from 0 to x+y+z-1 in
deadline order. Verification checks the original dates after compaction.
"""

import argparse
import math
import random
import sys
from collections import Counter, deque
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
for folder in ("calendars", "fixed_count", "anchors"):
    sys.path.insert(0, str(SCRIPTS / folder))
import check_maximum_plus_two as max_two
import check_minimum_minus_two as min_two
import check_upper_deadline as max_one
from check_two_classes import marks
from verify_theorems import construct_3visits_dmin_n_minus_1, verify_schedule


def two(a, i, b, j):
    """Two rotations under the ordinary density condition."""
    assert i*b+j*a <= a*b
    word = []
    s = t = 0
    for day in range(1, 3*b+1):
        if day*i//a > (day-1)*i//a:
            if s < 3*i:
                word.append(s % i)
                s += 1
        elif t < 3*j:
            word.append(i + t % j)
            t += 1
        if s == 3*i and t == 3*j:
            return word
    raise AssertionError("two rotations")


def floor_pair(a, i, b, j, d, k):
    """Sufficiency by rounding down both residual deadlines."""
    A, B = a*(d-k)//d, b*(d-k)//d
    return i*B+j*A <= A*B


def obstruction(a, i, b, j, d, k):
    """Return an alternative of Lemma 1, or None when (3) must work.

    We only call this after the floor test has failed. An alternative
    is only a necessary condition for failure. It causes this method to
    pass the profile to another branch.
    """
    W = a-i-a*k//d
    S = b-i-j-b*k//d
    assert min(W, S) >= 1
    if W == 1:
        return "W"
    if S == 1:
        return "S"
    if a*k % d == 0 or W >= j or math.gcd(W, j) != 1:
        return None

    # All candidates are ell0 + t*j, m0 + t*W, t >= 0. Increasing t
    # strictly decreases D and increases m*S - (ell-m)*(i-1).
    ell = pow(W, -1, j)
    m = (ell*W-1)//j
    assert 1 <= m < ell
    r = ell-m
    D = ell*a-m*b
    # Keep the exact second bound in (4), in particular when R*b is integral.
    if D < 0 or m*S > r*i + 2-ell + (m-1)*bool(b*k % d):
        return None
    if D == 0:
        assert (ell, m) == (2, 1) and (a*b-i*b-j*a)*d == k*a*b
    assert (r*i-m*S)*W < i
    return ell, m


def graph_word(a, i, b, j, U):
    """Solve (3) by relaxing signed edges. U counts unreserved dates."""
    last = 3*b
    dist = U[:last+1]
    todo = deque(range(last, -1, -1))
    pending = [True]*(last+1)

    def relax(t, cost):
        if cost >= dist[t]:
            return
        # Negative values would contradict the backward unit edges to 0.
        assert cost >= 0, (a, i, b, j, t)
        dist[t] = cost
        if not pending[t]:
            todo.append(t)
            pending[t] = True

    while todo:
        t = todo.popleft()
        pending[t] = False
        v = dist[t]
        if t:
            relax(t-1, v)
        if t < last:
            relax(t+1, v+U[t+1]-U[t])
        if t >= a:
            relax(t-a, v-(i-1)-(3 if t == a else 0))
        if t+b <= last:
            relax(t+b, v+U[t+b]-U[t]-j)

    assert dist[0] == 0 and dist[a] >= i+2
    assert all(dist[t+a]-dist[t] >= i-1 for t in range(last-a+1))
    assert all(dist[t+b]-dist[t] <= U[t+b]-U[t]-j for t in range(last-b+1))
    short = deque([0]*3 + list(range(1, i))*3)
    long = deque(list(range(i, i+j))*3)
    word = []
    for t in range(1, last+1):
        assert 0 <= dist[t]-dist[t-1] <= U[t]-U[t-1]
        if U[t] > U[t-1]:
            if dist[t] > dist[t-1] and short:
                word.append(short.popleft())
            elif long:
                word.append(long.popleft())
            else:
                word.append(None)
    assert not short and not long
    return word


def fixed(a, i, b, j, d, k, ids, by_floor):
    """Use the first or second construction of Lemma 1."""
    U = [t-t*k//d for t in range(3*max(b, d)+1)]
    if by_floor:
        word = two(U[a]-bool(a*k % d), i, U[b]-bool(b*k % d), j)
    else:
        word = graph_word(a, i, b, j, U)
    merged = []
    for t in range(1, len(U)):
        if U[t] == U[t-1]:
            r = t-U[t]-1
            if r < 3*k:
                merged.append(ids[i+j+r % k])
        elif U[t] <= len(word):
            tag = word[U[t]-1]
            if tag is not None:
                merged.append(ids[tag])
    return merged


def odd_short(A, x, B, y, C):
    """Section 3, y = 2q-1 and one task of deadline C."""
    q, D = A-x, 2*A-B
    assert D >= 1 and q*D < A and y == 2*q-1 and C > 2*A+q*D
    U, Z = list(range(x, x+y)), x+y
    columns = {j*D+1 for j in range(1, q+1)}
    rows = [U[:q], U[q:]+U[:1], U[1:q]+[Z]]
    word = []
    for row in rows:
        free, rest = iter(row), iter(range(x))
        word += [next(free) if t in columns else next(rest) for t in range(1, A+1)]
    return word + U[q:] + U[:q] + [Z, Z] + U[q:]


def chain(A, x, B, y, C, z):
    """Section 4, including v >= B. Check marks before assigning tasks."""
    w, u, v = B-x-y, B-A, C-B
    b, H = z-w, x*u
    assert w > 0 and b >= 0 and v > H and H < A and B-H >= w
    q, rem = divmod(v, B)
    # A full step v in (7) takes q periods, plus a step of size rem.
    M = [H+t for t in marks(rem, b-q*w, B, w)]
    assert len(M) == w and M[0] == H+1 and M[-1] <= B
    chosen = set(M)
    T = [0]
    for t in range(1, B+1):
        T.append(T[-1] + (t in chosen))
    assert q*w + T[rem] >= b+1
    for t in range(B):
        q1, t1 = divmod(t+v, B)
        assert q1*w + T[t1] - T[t] >= b

    word = [None]*(3*C+1)
    columns = [1+i*u for i in range(x+1)]
    stationary = sorted(set(range(1, B+1))-chosen-set(columns))
    assert len(stationary) == y
    for label, t in enumerate(stationary, x):
        for row in range(3):
            word[row*B+t] = label
    for i in range(1, x+1):
        word[columns[i]] = word[B+columns[i-1]] = i-1
        word[2*B+columns[i-2] if i > 1 else 1] = i-1
    assert word[M[0]] == x-1
    for j in range(1, 3*z+1):
        row, k = divmod(j, w)
        t = row*B+M[k]
        assert word[t] is None
        word[t] = x+y+(j-1) % z
    return [i for i in word if i is not None]


def scaled(u):
    base = [0, 2, 1, 4, 5, 3, 0, 6, 1, 2, 7, 8, 0, 3, 1,
            4, 5, 2, 6, 3, 7, 8, 4, 5, 6, 7, 8]
    word = {(t*u+1)//2: job for t, job in enumerate(base, 1)}
    D = 6*u
    free = [t for t in range(1, D+1) if t not in word]
    assert len(free) == D-12
    for job, t in enumerate(free, 9):
        for row in range(3):
            assert t+row*D not in word
            word[t+row*D] = job
    return [word[t] for t in sorted(word)]


def construct(A, x, B, y, C, z):
    assert 1 <= A < B < C and min(x, y, z) >= 1
    assert (A*B-x*B-y*A)*C >= z*A*B
    n = x+y+z
    ds = [A]*x + [B]*y + [C]*z
    if A >= n-1:
        return construct_3visits_dmin_n_minus_1(ds), "minimum-1"
    if C <= n+1:
        return max_one.construct(ds), "maximum+1"
    if C == n+2:
        return max_two.construct(ds)[0], "maximum+2"
    if A == n-2:
        if C > 3*n-3:
            return two(A, x, B, y) + list(range(x+y, n))*3, "append"
        return min_two.construct(ds)[0], "minimum-2"

    if x == A-1:
        if B >= 3*x+y+z:
            return list(range(x))*3 + list(range(x, n))*3, "one column"
        assert C >= 3*(x+y)+z
        return two(A, x, B, y) + list(range(x+y, n))*3, "append"

    triples = [(A, x, B, y, C, z), (A, x, C, z, B, y), (B, y, C, z, A, x)]
    # Try simple compression before solving any signed system.
    for floor in (True, False):
        obs = []
        for index, values in enumerate(triples):
            if floor:
                if not floor_pair(*values):
                    continue
            else:
                cert = obstruction(*values)
                obs.append(cert)
                if cert is not None:
                    continue
            first, second, third = list(range(x)), list(range(x, x+y)), list(range(x+y, n))
            ids = [first+second+third, first+third+second, second+third+first][index]
            return fixed(*values, ids, floor), "floor" if floor else "graph"

    ab, ac, bc = obs
    w, u = B-x-y, B-A
    if bc == "W":
        assert C > z*B
        if w == 1:
            return chain(A, x, B, y, C, z), "one mark"
        ell, m = ab
        assert C > z*(ell*(x+y)+1)
        if z >= 2 or ell >= 3:
            return two(A, x, B, y) + list(range(x+y, n))*3, "append"
        return odd_short(A, x, B, y, C), "odd"

    assert ab == "S" and 1 <= x*u <= A and z >= w >= 2
    if bc == "S":
        assert (A, x, B, y, C, z) == (3*u, 2, 4*u, 2, 6*u, 6*u-7)
        return scaled(u), "3:4:6"
    ell, m = bc
    assert ell*w-m*z == 1
    D = ell*B-m*C
    assert D > 0 and w*C-z*B > x*u
    return chain(A, x, B, y, C, z), "chain"


def profiles(limit, full):
    for A in range(2, limit-1):
        for B in range(A+1, limit):
            for C in range(B+1, limit+1):
                for x in range(1, A):
                    for y in range(1, ((A-x)*B-1)//A+1):
                        top = ((A-x)*B-y*A)*C//(A*B)
                        if not top:
                            continue
                        for z in range(1 if full else top, top+1):
                            yield A, x, B, y, C, z


def random_cases(trials, seed):
    rng = random.Random(seed)
    count = 0
    while count < trials:
        A = rng.randint(3, 300)
        B = rng.choice([A+1, rng.randint(A+1, 3*A), 2*A-1])
        C = rng.choice([B+1, rng.randint(B+1, 4*B), 2*B-rng.randrange(4)])
        x = rng.choice([1, rng.randint(1, A-1)])
        cap = ((A-x)*B-1)//A
        if cap < 1:
            continue
        y = rng.choice([cap, rng.randint(1, cap)])
        top = ((A-x)*B-y*A)*C//(A*B)
        if top:
            count += 1
            yield A, x, B, y, C, rng.choice([top, rng.randint(1, top)])


def check(stream):
    counts = Counter()
    for case in stream:
        A, x, B, y, C, z = case
        try:
            word, branch = construct(*case)
            verify_schedule(3, [A]*x + [B]*y + [C]*z, word)
        except Exception:
            print("failed", case)
            raise
        counts[branch] += 1
    print(sum(counts.values()), dict(sorted(counts.items())), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", type=int, default=12, dest="full")
    parser.add_argument("--frontier", type=int, default=18)
    parser.add_argument("--trials", type=int, default=100)
    parser.add_argument("--seed", type=int, default=382)
    args = parser.parse_args()
    assert __debug__, "use Python with assertions enabled"
    # Integral R*b strengthens (4). The weaker bound alone permits
    # a spurious D=0 certificate with ell=3,m=2 for this choice.
    assert obstruction(12, 6, 18, 7, 9, 1) is None
    print("all", args.full, end=" ")
    check(profiles(args.full, True))
    print("maximum z", args.frontier, end=" ")
    check(profiles(args.frontier, False))
    print("seed", args.seed, "trials", args.trials, end=" ")
    check(random_cases(args.trials, args.seed))


if __name__ == "__main__":
    main()
