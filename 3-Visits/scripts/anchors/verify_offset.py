#!/usr/bin/env python3
"""Verify complete positive-offset coverage trees, one per (n, c)."""

import argparse
import math
import sys


def requirements(word, n, c):
    if len(word) != 3*n:
        raise ValueError("wrong word length")
    dates = [[0] for _ in range(n)]
    for day, ch in enumerate(word, c+1):
        i = ord(ch)-ord("A")
        if not 0 <= i < n:
            raise ValueError("invalid label")
        dates[i].append(day)
    if any(len(row) != 4 for row in dates):
        raise ValueError("incorrect visit counts")
    return sorted(max(x, y-x, z-y) for _, x, y, z in dates)


def verify(n, c, stream):
    top = c+3*n-3
    scale = math.lcm(*range(1, top+1))
    weight = [0]+[2*scale//x for x in range(1, top+1)]
    bound = 2*scale
    nodes = empty = placed = 0
    todo = [(list(range(c+1, c+n+1)), [n-1]+[top]*(n-1))]
    while todo:
        lo, hi = todo.pop()
        nodes += 1
        fields = next(stream).split()
        if len(fields) == 3 and fields[0] == "s":
            j, m = map(int, fields[1:])
            if not (0 <= j < n and lo[j] <= m < hi[j]):
                raise ValueError(("invalid split", n, c, nodes, fields))
            todo.append((lo[:j]+[max(x, m+1) for x in lo[j:]], hi))
            todo.append((lo, [min(x, m) for x in hi[:j+1]]+hi[j+1:]))
            continue
        cost = sum(weight[x] for x in hi) + c*(scale//hi[0])
        if fields == ["-"]:
            if cost <= bound:
                raise ValueError(("nonempty box", n, c, nodes, lo, hi))
            empty += 1
            continue
        if len(fields) != 2 or fields[0] != "w":
            raise ValueError(("unknown record", n, c, nodes, fields))
        needed = requirements(fields[1], n, c)
        for i, d in enumerate(needed):
            if d <= lo[i] or cost > bound:
                continue
            # If this rank failed, all earlier ranks would be <= d-1.
            # The elementwise greatest such input gives the smallest cost.
            v = d-1
            if v >= hi[i]:
                raise ValueError(("too late", n, c, nodes, hi, needed))
            total = cost + c*(scale//min(v, hi[0])-scale//hi[0])
            for j in range(i, -1, -1):
                if hi[j] <= v:
                    break
                total += weight[v]-weight[hi[j]]
            if total <= bound:
                raise ValueError(("uncovered rank", n, c, nodes, i, hi, needed))
        placed += 1
    return nodes, empty, placed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, choices=range(3, 37))
    limit = parser.parse_args().limit
    total = [0, 0, 0]
    for n in range(3, limit+1):
        counts = [0, 0, 0]
        for c in range(1, n-1):
            row = verify(n, c, sys.stdin)
            for j, x in enumerate(row):
                counts[j] += x
                total[j] += x
        print(n, *counts, flush=True)
    if next(sys.stdin, None) is not None:
        raise ValueError("trailing data")
    print("verified through", limit, "nodes, empty, scheduled", *total)


if __name__ == "__main__":
    main()
