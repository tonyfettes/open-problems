"""Exact normalized check for the third deadline beside 12g and 21g."""

from functools import cache
from itertools import combinations_with_replacement

from verify_theorems import verify_schedule


def early_masks(holes, gap_limit, terminal_bound):
    """All ways one label can occupy its first one, two, or three early slots."""
    choices = []
    for i, first in enumerate(holes):
        if first > gap_limit:
            break
        one = 1 << i
        if first + terminal_bound > 144:
            choices.append(one)
        for j in range(i + 1, len(holes)):
            second = holes[j]
            if second - first > gap_limit:
                break
            two = one | (1 << j)
            if second + terminal_bound > 144:
                choices.append(two)
            for k in range(j + 1, len(holes)):
                if holes[k] - second > gap_limit:
                    break
                choices.append(two | (1 << k))
    return tuple(choices)


@cache
def four_long_labels(choices):
    used = {0}
    for _ in range(4):
        used = {old | mask for old in used for mask in choices if not old & mask}
    return used


def check_obstruction():
    count = 0
    for cols in combinations_with_replacement(range(1, 49), 3):
        fracs = sorted({c % 4 for c in cols} - {0})
        if fracs != list(range(1, len(fracs) + 1)):
            continue
        count += 1
        holes = [48 * row + col for row in range(3) for col in cols]
        long_union = four_long_labels(early_masks(holes, 84, 84))
        # For X, 4 times its normalized gap is strictly below 72.
        for mask in early_masks(holes, 71, 72):
            assert 0b111111111 ^ mask not in long_union
    assert count == 7928
    return count


def replay(g, cols, rows, deadlines):
    """Fill the unused columns with ordinary short labels and replay the entire word."""
    d = 12 * g
    short_labels = {}
    for c in range(1, d + 1):
        if c not in cols:
            short_labels[c] = len(short_labels)
    labels = {c: len(short_labels) + i for i, c in enumerate(deadlines)}
    word = []
    special = iter(rows)
    for _ in range(3):
        for c in range(1, d + 1):
            word.append(short_labels[c] if c in short_labels else labels[next(special)])
    word.extend(labels[c] for c in special)
    verify_schedule(3, [d] * len(short_labels) + list(deadlines.values()), word)


def check():
    count = check_obstruction()
    for g in range(1, 101):
        deadlines = dict.fromkeys("BCDF", 21 * g)
        replay(g, (6 * g, 9 * g, 12 * g), "XBC" "DFX" "BCX" "CDFBFD",
               {**deadlines, "X": 18 * g})
        replay(g, (3 * g, 6 * g, 7 * g, 9 * g), "ABAC" "XDAF" "BCXC" "FFDXDB",
               {**deadlines, "X": 16 * g, "A": 12 * g})
    print(f"Checked {count} normalized column triples and replayed 200 schedules.")


if __name__ == "__main__":
    check()
