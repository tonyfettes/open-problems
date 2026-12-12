"""Check the full atom lists for divisors of 30 and 36 with three visits."""

from check_sparse_harmonic_pumping import seed_word
from verify_theorems import verify_schedule


def packets(periods, modulus, width):
    """Yield primitive multisets of integer weight width*modulus.

    The selected terms always have total at most the target. A proper submultiset
    of positive integer mass means a reachable sum j*modulus below the target.
    """
    bad_subtotals = sum(1 << (j * modulus) for j in range(1, width))
    target = width * modulus
    live = []

    def visit(i, remaining, sums):
        if not remaining:
            yield tuple(live)
            return
        if i == len(periods):
            return
        period = periods[i]
        weight = modulus // period
        limit = remaining // weight
        for count in range(limit + 1):
            if sums & bad_subtotals:
                break
            yield from visit(i + 1, remaining - count * weight, sums)
            if count < limit:
                live.append(period)
                sums |= sums << weight
        del live[len(live) - count:]

    yield from visit(0, target, 1)


def check(modulus, width):
    periods = [p for p in range(1, modulus + 1) if modulus % p == 0]
    count = 0
    for atom in packets(periods, modulus, width):
        assert sum(modulus // period for period in atom) == modulus * width
        deadlines = [width * p for p in atom]
        word = seed_word(deadlines)
        if word is None:
            raise ValueError(f"unrealized packet {atom}")
        verify_schedule(3, deadlines, word)
        count += 1
    return count


if __name__ == "__main__":
    for modulus, width in [(30, 1), (30, 2), (36, 1)]:
        print(f"L={modulus} width={width}: {check(modulus, width)} checked", flush=True)
