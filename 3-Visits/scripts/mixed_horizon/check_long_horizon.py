#!/usr/bin/env python3
"""Audit block calendars at a long mixed horizon, including the restored visits."""

import argparse
from collections import Counter
from fractions import Fraction

from check_second_visit_exchange import audit, core, restore


def construct(w, a, b, c):
    """Return rows in triple, pair and singleton order. Required long triples go last."""
    r, n = w-a, b+c
    t = 3*a+2*b+c
    if n >= 3*a:
        v = (t-b)//2
        rows = ([(i, a+i, 2*a+i) for i in range(1, a+1)]
                + [(v+i, t-b+i) for i in range(1, b+1)])
        return "prefix", rows+[(i,) for i in range(3*a+1, v+1)]+[
            (i,) for i in range(v+b+1, t-b+1)]

    p, s, z = (3*r+1)//2, r % 2, n-3*r
    assert r >= 1 and p <= w
    label = ("from row two" if s else "whole columns") if z <= 0 else "one long"
    if z <= 0:
        m = p-s
        opening = list(range(1, p+1))
        if s:
            opening.append(w+1)
        fixed = [(i, w+i, 2*w+i) for i in range(p+1, w+1)]
        firsts = ([w+s+i for i in range(1, m+1)]
                  + [2*w+i for i in range(1, b-m+1)])
        singles = [(2*w+b-m+i,) for i in range(1, c+1)]
        returns = (list(range(2*w+p+z+1, 2*w+p+1))
                   + list(range(3*w+1, t+1)))
    elif r == 1:
        y = w//2+2
        assert b in (2, 3) and c == 4-b
        opening = [1, 2, 3]
        fixed = [(i, w+i, 2*w+i) for i in range(4, y)]
        fixed += [(i, w+i+1, 2*w+i+b-1) for i in range(y, w-b+2)]
        fixed += [(w+1-b+i, 2*w+2-b+i, 3*w+i) for i in range(1, b+1)]
        firsts = [w+1+i for i in range(1, b)]+[w+y]
        returns = [2*w+y+i-1 for i in range(1, b)]+[t]
        singles = [(w+3,)]*(3-b)+[(2*w+3,)]
        label = f"r=1 b={b}"
    else:
        assert z == 1 and c >= 1-s
        shift = max(0, (4*w-t)//2)
        if shift:
            label = "shifted"
        end = shift+1
        opening = [1]+list(range(end+1, end+p+s))
        fixed = [(i, w+i, 2*w+i) for i in range(2, w+1)
                 if not end < i <= end+p]
        fixed.append((w+1, 2*w+1, 3*w+1))
        firsts = ([w+end+i for i in range(1, p+1)]
                  + [2*w+end+i for i in range(1, b-p+1)])
        singles = [(end+p,)]*(1-s)+[(2*w+end+b-p+i,) for i in range(1, c+s)]
        returns = list(range(3*w+2, t+1))
    early = [tuple(opening[j:j+3]) for j in range(0, len(opening), 3)]
    return label, early+fixed+list(zip(firsts, returns, strict=True))+singles


def grid(limit, stride):
    events = Counter()
    for w in range(3, limit+1):
        for a in range(2, w+1):
            r = w-a
            room = 1-Fraction(1, w)-Fraction(a-1, w+1)
            # The count of singles is <= 3a-2. Also 3b <= T-1, so b <= 6a-3.
            for b in range(6*a-2):
                for c in range(max(0, min(4*w-3*a-2*b, 3*r+1-b), b+1-3*a), 3*a-1):
                    t = 3*a+2*b+c
                    if t < 4*w and (b+c <= 3*r or 2*b <= 3*r):
                        continue
                    cap, end = (2*t-2)//3, t-1
                    if t+b > 2*cap+1 or Fraction(b, cap)+Fraction(c, end) > room:
                        continue
                    if r == 0:
                        assert b+c <= 2
                        events["minimum minus two"] += 1
                        continue
                    if b+c < 3*a and b+c > 3*r:
                        assert b+c == 3*r+1 and c
                        assert r == 1 or (w >= 7 and w-2*r in (1, 2))
                    label, rows = construct(w, a, b, c)
                    counts = [3]*a+[2]*b+[1]*c
                    # Audit even the smallest deadlines implied by the separate ranks.
                    need = int(label in ("one long", "shifted"))
                    if label.startswith("r=1"):
                        need = (w+1)//2
                        assert (Fraction(w-r-need+1, w)+Fraction(need-1, w+1)
                                + Fraction(b, cap)+Fraction(c, end)) > 1
                    triples = [w]*(a-need)+[w+1]*need
                    audit(rows, triples+[(t+i)//2 for i in range(1, b+1)]
                          + [(2*(t+i)+1)//3 for i in range(1, c+1)], counts)
                    if events[label] % stride == 0:
                        ds = [w]+[w+1]*(a-1)+[cap]*b+[end]*c
                        actual, tail = core(ds)
                        assert actual == counts, (w, a, b, c)
                        restore(ds, rows, tail, Counter())
                        events["restored"] += 1
                    events[label] += 1
    return events


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=13)
    parser.add_argument("--stride", type=int, default=100)
    args = parser.parse_args()
    print(dict(sorted(grid(args.limit, args.stride).items())))


if __name__ == "__main__":
    main()
