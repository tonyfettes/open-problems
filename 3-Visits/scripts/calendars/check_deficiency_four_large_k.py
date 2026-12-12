"""Verify all large-width core counts with four vacant columns."""

from check_exceptional_words import (calendar, cycle_weights, edges,
                                     minimal_cycle_weights, verify_coverage)


# Minimum width, Cauchy weights, and schedule words. The letter after the
# exceptional alphabet, when present, represents one movable common task.
ROWS = {
    7: (
        97,
        [
            (1, 0, 0, 0, 0, 0, 0), (1, 1, 0, 0, 0, 0, 0), (1, 1, 1, 0, 0, 0, 0),
            (1, 1, 1, 1, 0, 0, 0), (1, 1, 1, 1, 1, 0, 0), (1, 1, 1, 1, 1, 1, 0),
            (1, 1, 1, 1, 1, 1, 1), (2, 2, 2, 2, 2, 2, 1), (4, 2, 1, 1, 1, 1, 1),
            (2, 2, 1, 1, 1, 1, 1), (2, 2, 2, 1, 1, 1, 1), (5, 5, 4, 4, 2, 2, 2),
            (2, 1, 1, 1, 1, 1, 1), (3, 3, 2, 2, 2, 1, 1),
        ],
        [
            'HHHABCDEFGABCDEABCDEFFGG', 'AAABCDEFGBCDEFGBCDEFG',
            'ABABABCDEFGCDEFGCDEFG', 'ABCDEABCDEABCDEFGFGFG',
            'EFGABCDEFGABCDEFGABCD', 'BBBACDCADEFGACDEFGEFG',
            'AAABCDBCDEFGBCDEFGEFG', 'AEFGABCDAEFGBCDEFGBCD',
            'AEFGBACDEFGABCDEFGBCD',
        ],
    ),
    8: (
        97,
        [
            (1, 0, 0, 0, 0, 0, 0, 0), (1, 1, 0, 0, 0, 0, 0, 0), (1, 1, 1, 0, 0, 0, 0, 0),
            (1, 1, 1, 1, 1, 0, 0, 0), (1, 1, 1, 1, 1, 1, 0, 0), (1, 1, 1, 1, 1, 1, 1, 0),
            (1, 1, 1, 1, 1, 1, 1, 1), (2, 2, 2, 2, 2, 2, 2, 1), (2, 2, 2, 2, 1, 1, 1, 1),
            (4, 2, 1, 1, 1, 1, 1, 1), (2, 2, 1, 1, 1, 1, 1, 1), (4, 3, 3, 3, 3, 3, 3, 2),
            (3, 3, 3, 3, 3, 3, 3, 2), (2, 2, 2, 1, 1, 1, 1, 1), (3, 2, 2, 1, 1, 1, 1, 1),
            (3, 3, 3, 2, 2, 2, 2, 2), (5, 5, 5, 3, 3, 3, 3, 3),
        ],
        [
            'AAABCDEFGHBCDEFGHBCDEFGH', 'ABABABCDEFGHCDEFGHCDEFGH',
            'ABCDABCDABCDEFGHEFGHEFGH', 'ABCDEFGHABCDEFGHABCDEFGH',
            'CDEFGHABCDEFGHABCDEFGHAB', 'DEFGHABCDEFGHABCDEFGHABC',
            'EFGHABCDEFGHABCDEFGHABCD', 'DDDEABCGABCFABCEFGHEFGHH',
            'EEEGABCDABCDHGFDCBAHGFHF', 'HGEFABCDEGFAABCDEFGHBCDH',
            'HEFGABCDEFGHABCDEFGHABCD', 'AAAHBCDEBCFGBCDEFGHDEFGH',
            'AAABCDEFBGHCBCDEFGHDEFGH', 'EEEFABCDABCDHGFDCBAHGFHG',
            'DDDFABCEABCGHGFECBAHGFEH', 'AAABCDEBCFGHBCDEFGHDEFGH',
            'EFGHABCDABCDABCDEFGHEFGH',
        ],
    ),
    9: (
        97,
        [
            (1, 0, 0, 0, 0, 0, 0, 0, 0), (1, 1, 0, 0, 0, 0, 0, 0, 0), (1, 1, 1, 0, 0, 0, 0, 0, 0),
            (1, 1, 1, 1, 0, 0, 0, 0, 0), (1, 1, 1, 1, 1, 0, 0, 0, 0), (1, 1, 1, 1, 1, 1, 0, 0, 0),
            (1, 1, 1, 1, 1, 1, 1, 0, 0), (1, 1, 1, 1, 1, 1, 1, 1, 0), (1, 1, 1, 1, 1, 1, 1, 1, 1),
            (3, 2, 2, 1, 1, 1, 1, 1, 1), (2, 2, 2, 2, 2, 2, 1, 1, 1), (5, 3, 3, 2, 2, 2, 2, 2, 2),
            (2, 2, 2, 1, 1, 1, 1, 1, 1), (3, 3, 3, 3, 3, 3, 2, 2, 2), (2, 2, 1, 1, 1, 1, 1, 1, 1),
            (3, 3, 3, 2, 2, 2, 2, 2, 2), (3, 3, 2, 2, 2, 2, 2, 2, 2), (6, 6, 4, 4, 4, 4, 4, 3, 3),
            (8, 8, 5, 5, 5, 5, 5, 4, 4), (10, 10, 6, 6, 6, 6, 6, 5, 5),
        ],
        [
            'AAABCBBCCDEFGHIDEFDEGHFIGHI', 'AAABCBDBCEFGHIDCEFGDHEIFGHI',
            'AAABCBDEFGHICBDECFGHIDEFGHI', 'ABCABCADEFGHBCIDEFGHDEFGHII',
            'ABCABCADEFGHIBCDEFGHIDEFGHI', 'AABACDEFBCDEFGHIBCDEFGHIGHI',
            'ABCGDEFABCHIDEFAGBCDEFHIGHI', 'ABABABCDEFGHICDEFGHCDEFGIHI',
            'AABACBDEFGHIBCDEFGCDHEIFGHI', 'ABAACDBEFGHIBCDEFGHCIDEFGHI',
            'ABCDABCEFGHIABCDEFGHIDEFGHI',
        ],
    ),
    10: (
        97,
        [
            (1, 0, 0, 0, 0, 0, 0, 0, 0, 0), (1, 1, 0, 0, 0, 0, 0, 0, 0, 0),
            (1, 1, 1, 0, 0, 0, 0, 0, 0, 0), (1, 1, 1, 1, 1, 1, 1, 0, 0, 0),
            (1, 1, 1, 1, 1, 1, 1, 1, 0, 0), (1, 1, 1, 1, 1, 1, 1, 1, 1, 0),
            (1, 1, 1, 1, 1, 1, 1, 1, 1, 1), (4, 3, 2, 2, 2, 2, 2, 2, 2, 2),
            (5, 3, 2, 2, 2, 2, 2, 2, 2, 2), (2, 2, 2, 2, 2, 1, 1, 1, 1, 1),
            (2, 2, 1, 1, 1, 1, 1, 1, 1, 1),
        ],
        [
            'AAABCDEFGHIJBCDEFGHIJBCDEFGHIJ', 'ABABABCDEFGHIJCDEFGHIJCDEFGHIJ',
            'ABCDEFGHIJABCDEFGHIJABCDEFGHIJ', 'BCDEFGHIJABCDEFGHIJABCDEFGHIJA',
            'CDEFGHIJABCDEFGHIJABCDEFGHIJAB', 'FGHIJABCDEFGHIJABCDEFGHIJABCDE',
            'HIJABCDEFGHIJABCDEFGHIJABCDEFG', 'IJABCDEFGHIJABCDEFGHIJABCDEFGH',
            'JABCDEFGHIJABCDEFGHIJABCDEFGHI', 'AAACEBFGHIJDBCDEFGHIJBCDEFGHIJ',
            'BBBCADEFAGHIACDEFGHIJCDEFGHIJJ', 'AAAJCBDEFGHIBCDEFGHIJBCDEFGHIJ',
            'JIHGABCDABEFJIHGFEDCBAJIHGFEDC',
        ],
    ),
    11: (
        97,
        [
            (1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0), (1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0),
            (1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1), (2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1),
            (3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1), (5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2),
            (2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1),
        ],
        [
            'KJIHABCDAEFGKJIHGFEDCBAKJIHGFEDCB',
        ],
    ),
    12: (
        97,
        [
            (1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0), (1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0),
            (1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1), (3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2),
            (5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
        ],
        [
            'AAABCDEBFGHIJKLCBDEFGHICDJEKFLGHIJKL', 'AABACDEFGHIJKLBCDEFGHIJBCKLDEFGHIJKL',
            'ABCDEFGHIJKLABCDEFGHIJKLABCDEFGHIJKL',
        ],
    ),
}

WORDS = {k: words for k, (_, _, words) in ROWS.items()}


def check_cycle_pruning():
    # Compare the signs before and after pruning, including unit boundaries.
    weights = cycle_weights(2, edges(2, "AABBAB", 2))
    retained = minimal_cycle_weights(weights, 3)
    assert 0 < len(retained) < len(weights)
    outcomes = set()
    for d in range(3, 11):
        for a in range(1, 3*d + 1):
            for b in range(a, 3*d + 1):
                values = (d, a, b, 1)
                def fails(cycles):
                    return any(sum(x*y for x, y in zip(w, values)) < 0 for w in cycles)
                original = fails(weights)
                assert original == fails(retained)
                outcomes.add(original)
    assert outcomes == {False, True}


def check():
    check_cycle_pruning()
    assert set(ROWS) == set(range(7, 13))
    for k, (minimum_d, weights, words) in ROWS.items():
        verify_coverage(k, 4, (weights, words), integer=True,
                        minimum_d=minimum_d, prune_cycles=True)
        # Uniform exceptional periods attain density one for each k.
        calendar(400, 4, (100*k,) * k, words)
        print(f"k={k:2d}, D >= {minimum_d}: {len(words)} words, unsat", flush=True)
    calendar(104, 4, (130,) + (195,) * 6, WORDS[7])
    print("Verified six unbounded rows and replayed seven density-one calendars.")


if __name__ == "__main__":
    check()
