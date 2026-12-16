#!/usr/bin/env python3
"""Check the exact tradeoff, including the calendar after assigning every final job."""

import argparse
from collections import Counter

from check_second_visit_exchange import audit


def interval(a, b):
    return set(range(a+1, b+1))


def maximum(k):
    return 452*k*k+8*k


def failed_placement(k):
    pairs = [(d, q, q+d) for d, lo, hi in [(12*k, k, 8*k), (20*k, 8*k, 13*k),
                                           (24*k, 20*k, 24*k)]
             for q in range(lo+1, hi+1)]
    assert len({t for _, q, m in pairs for t in (q, m)}) == 32*k
    assert sum(m for _, _, m in pairs) == maximum(k)
    assert sum((d <= 32*k)+(m <= 32*k)+(m+d <= 32*k) for d, _, m in pairs) == 34*k


def optimal(k, x):
    e = (2*k-x+1)//2
    positions = interval(8*k-e, 8*k) | interval(8*k+e, 24*k)
    holes = interval(k, 2*k+x) | interval(8*k-e, 8*k)
    starts = interval(0, 8*k+e) - holes
    pairs = [(12*k, v, v+12*k) for v in starts]
    pairs.extend((12*k, k+i, 9*k+i) for i in range(1, x+1))
    high = interval(10*k+x, 10*k+x+e) | interval(20*k+e, 24*k)
    middle = positions - {m for _, _, m in pairs} - high
    pairs.extend((20*k, v, v+20*k) for v in middle)
    pairs.extend((24*k, v, v+24*k) for v in high)
    assert Counter(d for d, _, _ in pairs) == {12*k: 7*k, 20*k: 5*k, 24*k: 4*k}
    assert all(1 <= q <= d and 1 <= m <= q+d for d, q, m in pairs)
    assert sum(m <= d for d, _, m in pairs) == x
    assert sum(m != q+d for d, q, m in pairs) == x
    assert sum(m for _, _, m in pairs) == maximum(k)-e*e
    reserved = {t for _, q, m in pairs for t in (q, m)}
    assert len(reserved) == 32*k
    pairs.sort(key=lambda p: p[0]+p[2])
    slots = sorted(interval(0, 48*k) - reserved)
    rows = []
    for (d, q, m), t in zip(pairs, slots, strict=True):
        assert t <= m+d
        rows.append(tuple(sorted((q, m, t))))
    audit(rows, [d for d, _, _ in pairs], [3]*len(rows))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=10)
    args = parser.parse_args()
    checks = 0
    for k in range(1, args.limit+1):
        failed_placement(k)
        for x in range(k+1):
            optimal(k, x)
            checks += 1
    print(f"{args.limit} failing maximizers, {checks} optimal completed placements")


if __name__ == "__main__":
    main()
