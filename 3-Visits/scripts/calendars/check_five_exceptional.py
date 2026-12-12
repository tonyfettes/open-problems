"""Verify the twelve unbounded rows and recover calendars at small scales."""

from itertools import combinations_with_replacement
from math import prod

from check_exceptional_words import calendar, verify_coverage
from five_exceptional_catalogue import FIVE, INTEGER_ROWS


def check():
    assert set(FIVE) == set(range(3, 15))
    counts = []
    for r, case in FIVE.items():
        verify_coverage(5, r, case, integer=r in INTEGER_ROWS)
        found = 0
        for d in range(r + 1, 16):
            n = d-r+5
            cap = 3*n-3
            for prefix in combinations_with_replacement(range(1, cap+1), 4):
                if r >= 4 and prefix[1] >= n-1:
                    continue
                if r == 5 and prefix[-1] <= d:
                    continue
                den = prod(prefix)
                room = r*den - d*sum(den//x for x in prefix)
                if room <= 0:
                    continue
                e = max(prefix[-1], (d*den + room - 1)//room)
                if e <= cap:
                    calendar(d, r, (*prefix,e), case[1])
                    found += 1
        counts.append(found)
    # At density one this family requires one of the common tasks to move.
    mobile_words = [word for word in FIVE[3][1] if "F" in word]
    assert mobile_words
    for word in mobile_words:
        calendar(60, 3, (84, 105, 105, 105, 105), [word])
    print(f"Five exceptions: proved all {len(FIVE)} rows and replayed {sum(counts)} "
          f"small calendars plus {len(mobile_words)} mobile-task witnesses at D=60.")


if __name__ == "__main__":
    check()
