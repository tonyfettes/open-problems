#!/usr/bin/env python3
"""Verify a prefix-scaling proof tree with exact integer arithmetic.

Usage: python3 -B verify_prefix_scale.py N NUM DEN < tree
   or: python3 -B verify_prefix_scale.py --fixed FIRST LAST < tree
All boxes, split points and words are untrusted. No search code is imported.
"""

import argparse
import math
import sys


def need(word, n):
    """Exact sorted maximum gaps, including the first wait."""
    if len(word) != 3*n:
        raise ValueError("wrong word length")
    dates = [[0] for _ in range(n)]
    for t, ch in enumerate(word, 1):
        j = ord(ch)-ord("A")
        if not 0 <= j < n:
            raise ValueError("unknown label")
        dates[j].append(t)
    if any(len(row) != 4 for row in dates):
        raise ValueError("wrong multiplicity")
    return sorted(max(a, b-a, c-b) for _, a, b, c in dates)


def verify(n, num, den, scaled, lines, fixed=False):
    """Cover [1,3n-3]^n in sorted order by a preorder binary tree."""
    D = 3*n-3
    shift = int(scaled)
    unit = math.lcm(*range(1, D+shift+1))
    bound = num*unit
    # In the scaled case the condition is strict, and the last label
    # contributes only (1-c)/(d+1). Otherwise use ordinary density <= c.
    if scaled:
        bound -= 1
    weights = [0]+[den*unit//(d+shift) for d in range(1, D+1)]
    last = ([0]+[(den-num)*unit//(d+1) for d in range(1, D+1)]
            if scaled else weights)
    words = []
    todo = [([1]*n, [D]*n)]
    nodes = empty = placed = 0
    while todo:
        lo, hi = todo.pop()
        nodes += 1
        line = next(lines).strip()
        if line.startswith("s "):
            j, m = map(int, line[2:].split())
            if not (0 <= j < n and lo[j] <= m < hi[j]):
                raise ValueError(("invalid split", n, nodes, line, lo, hi))
            # All ranks from j onward are at least m+1 on the right.
            right = lo[:j]+[max(m+1, x) for x in lo[j:]]
            left = [min(m, x) for x in hi[:j+1]]+hi[j+1:]
            todo.append((right, hi))
            todo.append((lo, left))
            continue
        cost = sum(weights[x] for x in hi[:-1])+last[hi[-1]]
        if line == "e":
            # At beta_n, this single upper corner is excepted. Every
            # strictly smaller vector in this box has greater density.
            if (not fixed or scaled or cost != bound
                    or hi != [n-1]+[n]*(n-2)+[n+1]):
                raise ValueError(("invalid exception", n, nodes, hi))
            continue
        if line == "-":
            if cost <= bound:
                raise ValueError(("box still contains its upper corner", n, nodes))
            empty += 1
            continue
        if line.startswith("w "):
            req = need(line[2:], n)
            words.append(req)
        elif line.startswith("r "):
            index = int(line[2:])
            if not 0 <= index < len(words):
                raise ValueError(("unknown word", index))
            req = words[index]
        else:
            raise ValueError(("unknown record", n, nodes, line))

        # Test directly for an uncovered vector. If rank j fails,
        # all ranks through j are <= req[j]-1. The largest such vector
        # has the least cost. This works even if many entries are equal.
        for j, r in enumerate(req):
            if lo[j] >= r:
                continue
            if hi[j] < r:
                bad = cost
            else:
                bad = cost
                for k in range(j, -1, -1):
                    if hi[k] < r:
                        break
                    table = last if k == n-1 else weights
                    bad += table[r-1]-table[hi[k]]
            if bad <= bound:
                raise ValueError(("uncovered rank", n, nodes, j, lo, hi, req))
        placed += 1
    return nodes, empty, placed, len(words)


def replay(N, num, den, stream):
    if not 2 <= N <= 40 or not 0 < num < den:
        raise ValueError("invalid parameters")
    # Assumptions in the scaling proof, tested as rational inequalities.
    if N*(den-num) < num or (3*(N-1)*num+den)*(3*N-1) >= (3*N-2)*3*N*num:
        raise ValueError("parameters outside the reduction")
    lines = iter(stream)
    totals = [0]*4
    for n in range(2, N+1):
        result = verify(n, num, den, n == N, lines)
        print(n, *result, flush=True)
        totals = [a+b for a, b in zip(totals, result)]
    if next(lines, None) is not None:
        raise ValueError("trailing data")
    print("verified", N, num, den, "nodes, empty, scheduled, words", *totals)


def replay_fixed(first, last, stream):
    if not 2 <= first <= last <= 40:
        raise ValueError("invalid task count")
    lines = iter(stream)
    totals = [0]*4
    for n in range(first, last+1):
        den = n**3-n
        result = verify(n, den+2, den, False, lines, fixed=True)
        nodes, empty, placed, words = result
        if 2*(empty+placed+1) != nodes+1:
            raise ValueError(("expected exactly one exception", n))
        print(n, *result, flush=True)
        totals = [a+b for a, b in zip(totals, result)]
    if next(lines, None) is not None:
        raise ValueError("trailing data")
    print("verified fixed", first, last, "nodes, empty, scheduled, words", *totals)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixed", action="store_true")
    parser.add_argument("parameters", nargs="+", type=int)
    args = parser.parse_args()
    try:
        if args.fixed and len(args.parameters) == 2:
            replay_fixed(*args.parameters, sys.stdin)
        elif not args.fixed and len(args.parameters) == 3:
            replay(*args.parameters, sys.stdin)
        else:
            parser.error("expected N NUM DEN or --fixed FIRST LAST")
    except StopIteration:
        sys.exit("truncated proof")
