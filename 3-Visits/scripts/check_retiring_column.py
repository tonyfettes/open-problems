"""Exhaust the local three-visit phase bound on compact virtual calendars."""

from itertools import combinations


def check():
    cases = failing = 0
    for total in (3, 6, 9, 12):
        for dates in combinations(range(1, total + 1), 3):
            starts = (0, *dates[:2])
            gaps = [t-u for u, t in zip(starts, dates)]
            for h in range(1, 8):
                for p in range(4):
                    for deadline in {max(gaps), max(gaps)+1, max(gaps)+2}:
                        s = deadline-p*h
                        if p < 3 and s > h:
                            continue
                        bad = 0
                        for c in range(1, h+1):
                            cuts = (c, c+h, c+2*h)
                            actual = [t + sum(z <= t for z in cuts) for t in dates]
                            largest = max(t-u for u, t in zip((0, *actual[:2]), actual))
                            bad += largest > deadline+p
                        bound = min(3-p, total//deadline)*max(0, s)
                        assert bad <= bound, (dates, h, p, deadline, bad, bound)
                        cases += 1
                        failing += bool(bad)
    print(f"{cases} local phase counts verified, {failing} with a forbidden phase")


if __name__ == "__main__":
    check()
