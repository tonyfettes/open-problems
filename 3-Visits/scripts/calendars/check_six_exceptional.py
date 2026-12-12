"""Verify the unbounded six-exception rows and replay density-one calendars."""

from fractions import Fraction

from check_exceptional_words import calendar, verify_coverage
from six_exceptional_catalogue import SIX


def check():
    assert set(SIX) == set(range(4, 18))
    count = 0
    for r, case in SIX.items():
        verify_coverage(6, r, case, integer=True)
        # Both profiles have exceptional density exactly r/D. They satisfy
        # the core upper bound and the second-smallest/unique-long reductions.
        for scale, deadlines in (
            (16, (64, 64, 128, 128, 128, 128)),
            (60, (228, 285, 380, 380, 570, 570)),
        ):
            d = scale * r
            assert sum(Fraction(d, e) for e in deadlines) == r
            calendar(d, r, deadlines, case[1])
            count += 1
        print(f"r={r:2d}: {len(case[1])} words, {len(case[0])} weights, unsat", flush=True)
    print(f"Proved {len(SIX)} unbounded rows and replayed {count} density-one calendars.")


if __name__ == "__main__":
    check()
