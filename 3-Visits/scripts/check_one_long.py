"""Check the one-long construction and the sharp thresholds for two exceptions."""

from fractions import Fraction
from functools import cache
from math import ceil


def one_long_word(deadlines):
    n = len(deadlines)
    short = sorted((i for i, d in enumerate(deadlines) if d < n), key=deadlines.__getitem__)
    if not short:
        return list(range(n)) * 3

    long_job, = (i for i, d in enumerate(deadlines) if d > n)
    neutral = iter(i for i, d in enumerate(deadlines) if d == n)
    phases = [0]
    for task in short:
        phases.append(phases[-1] + n - deadlines[task])

    first = [short[0], *short]
    second = [*short, long_job]
    third = [*short[1:], long_job, long_job]
    rows = [[None] * n for _ in range(3)]
    for row, tasks in zip(rows, (first, second, third)):
        for phase, task in zip(phases, tasks, strict=True):
            row[phase] = task

    for phase in range(n):
        if rows[0][phase] is None:
            task = next(neutral)
            for row in rows:
                row[phase] = task
    return rows[0] + rows[1] + rows[2]


def check_word(deadlines, word):
    n = len(deadlines)
    assert len(word) == 3 * n
    dates = [[] for _ in deadlines]
    for day, task in enumerate(word, 1):
        assert 0 <= task < n
        dates[task].append(day)
    for d, visits in zip(deadlines, dates):
        assert len(visits) == 3
        assert visits[0] <= d
        assert visits[1] - visits[0] <= d and visits[2] - visits[1] <= d


def check_one_long(max_n):
    checked = 0
    for n in range(2, max_n + 1):
        # Enumerate fast deficits in nondecreasing order. Stop as soon as their
        # accumulated excess U reaches 1: no finite choice of M can allow them.
        def visit(deficits, minimum, excess):
            nonlocal checked
            smallest_long = max(n + 1, ceil(n / (1 - excess)))
            fast = [n - h for h in deficits]
            deadlines = [*fast, smallest_long, *([n] * (n - len(fast) - 1))]
            assert sum(Fraction(1, d) for d in deadlines) <= 1
            check_word(deadlines, one_long_word(deadlines))
            checked += 1
            if len(fast) == n - 1:
                return
            for h in range(minimum, n):
                new_excess = excess + Fraction(h, n - h)
                if new_excess >= 1:
                    break
                visit((*deficits, h), h, new_excess)

        visit((), 1, Fraction())
    return checked


def has_word(deadlines, require_all_seen=False):
    """Enumerate all legal next visits, identifying equal tasks in equal states."""
    n = len(deadlines)

    @cache
    def search(day, visits):
        if day == 3 * n + 1:
            return True
        due = sorted((last + deadlines[i], i) for i, (last, k) in enumerate(visits) if k < 3)
        if any(limit < day + rank for rank, (limit, _) in enumerate(due)):
            return False
        all_seen = all(k for _, k in visits)
        tried = set()
        for _, i in due:
            last, k = visits[i]
            if require_all_seen and k == 2 and not all_seen:
                continue
            key = (deadlines[i], last, k)
            if key in tried:
                continue
            tried.add(key)
            changed = visits[:i] + ((day, k + 1),) + visits[i + 1:]
            if search(day + 1, changed):
                return True
        return False

    return search(1, ((0, 0),) * n)


def check_two_exceptions():
    thresholds = 0
    for n in range(3, 9):
        for h in range(1, n // 2 + 1):
            ordinary = (n - h,) + (n,) * (n - 2)
            assert not has_word(ordinary + (n + h,))
            assert has_word(ordinary + (n + h + 1,))
            thresholds += 1
        ordinary = (n - 1,) + (n,) * (n - 2)
        assert not has_word(ordinary + (2 * n - 1,), require_all_seen=True)
        assert has_word(ordinary + (2 * n,), require_all_seen=True)
        thresholds += 1
    return thresholds


def check_explicit_words(max_n):
    checked = 0
    for n in range(3, max_n + 1):
        for h in range(1, n // 2 + 1):
            ordinary = (n - h,) + (n,) * (n - 2)
            neutral = iter(range(1, n - 1))
            frame = [0 if phase in (0, h) else next(neutral) for phase in range(n)]
            word = frame * 3
            # A and D consume the first and last three occurrences of their
            # joint phases 1 and h+1. The other letters keep their phases.
            selected = [j * n + q for j in range(3) for q in (0, h)]
            for i, day in enumerate(selected):
                word[day] = 0 if i < 3 else n - 1
            check_word(ordinary + (n + h + 1,), word)
            checked += 1

        early = list(range(1, n - 2))
        c, d = n - 2, n - 1
        word = early + [d, 0, c] + early + [0, c] + early + [0, d, c, d]
        check_word((n - 1,) + (n,) * (n - 2) + (2 * n,), word)
        assert len(set(word[:n])) == n
        checked += 1
        if n >= 4:
            neutral = list(range(3, n))
            word = [1, 2, 0] + neutral + [1, 0, 2] + neutral + [0, 1, 2] + neutral
            check_word((n - 1, n + 1, n + 1) + (n,) * (n - 3), word)
            checked += 1
    return checked


if __name__ == "__main__":
    print("Unit-density one-long constructions:", check_one_long(25))
    print("Explicit threshold and pooled-slack words:", check_explicit_words(100))
    print("Threshold pairs independently searched:", check_two_exceptions())
