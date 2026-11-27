"""Complete the d - 3, n, 1 family at every admissible integer profile."""

from check_four_long_tasks import construct as four_long, from_rows
from check_near_harmonic_outlier import construct as near_harmonic
from check_separated_period_outlier import construct as separated_word
from check_sparse_harmonic_pumping import seed_word
from check_upper_deadline import two_period_word
from second_minimum import construct_second_minimum
from verify_theorems import verify_schedule


def small_boundary(d, f, n):
    denominator = 3*f - d*n
    tight_e = (d*f + denominator - 1) // denominator
    ds = [d]*(d-3) + [f]*n + [tight_e]
    word = seed_word(ds)
    assert word is not None
    verify_schedule(3, ds, word)
    return word


def construct(d, f, n, e):
    if d < 3 or f < d or n < 0 or e < 1 or e * (3*f - n*d) < d*f:
        raise ValueError("invalid family or density exceeds one")
    ds = [d]*(d-3) + [f]*n + [e]
    if n <= 3:
        return construct_second_minimum(ds)
    if f >= 3*d:
        return separated_word(d, f, d-3, n, e)
    if n == 4:
        return four_long(d, f, e)
    # The ordinary classes contain d-3+n labels.
    if e >= 3*(d-3+n) + 1:
        return two_period_word(ds[:-1]) + [len(ds)-1]*3

    if n == 5:
        if f == 2*d:
            assert e >= 2*d
            return two_period_word(ds[:-1] + [2*d])
        if f == 2*d+1:
            return near_harmonic(d, 2, 1, d-3, n, e)
        if f > 2*d+1:
            return from_rows(d, (1, 2, 3), "XXX" "BCD" "FGB" "CDFGBCDFG",
                             alphabet="BCDFGX")
        a = 2*d - f
        assert 4*a+1 <= d
        return from_rows(d, (a+1, 2*a+1, 3*a+1), "XBC" "DFG" "BCX" "DFGBCXDFG",
                         alphabet="BCDFGX")
    if n == 6:
        if f == 2*d+1:
            return near_harmonic(d, 2, 1, d-3, n, e)
        if f >= 2*d+3:
            return from_rows(d, (1, 2, 3), "XXX" "BCD" "FGH" + "BCDFGH"*2,
                             alphabet="BCDFGHX")
        assert f == 2*d+2 and d <= 10
        return small_boundary(d, f, n)
    if n == 7:
        p = d//2+1
        if f >= 2*d+p+2 and p+2 <= d:
            return from_rows(d, (p, p+1, p+2), "XBC" "XDF" "GHI" + "X" + "BCDFGHI"*2,
                             alphabet="BCDFGHIX")
        assert d < 34
        return small_boundary(d, f, n)
    assert n == 8 and f == 3*d-1
    return near_harmonic(d, 3, -1, d-3, n, e)


def check():
    count = 0
    for d in range(3, 71):
        for f in range(d, 4*d + 1):
            for n in range((3*f-1)//d + 1):
                den = 3*f - d*n
                e = (d*f + den-1)//den
                verify_schedule(3, [d]*(d-3) + [f]*n + [e], construct(d, f, n, e))
                count += 1
    print(f"Verified {count} profiles at the smallest admissible exceptional deadline.")


if __name__ == "__main__":
    check()
