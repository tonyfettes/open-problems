"""All-scale five-exception certificate. F denotes one movable common task."""

INTEGER_ROWS = {9, 3, 7}

FIVE = {
    3: (
        [
            (2, 1, 0, 0, 0), (2, 1, 1, 1, 1), (2, 2, 1, 1, 1),
            (2, 2, 2, 1, 1), (2, 2, 2, 2, 1), (3, 2, 2, 2, 2),
            (3, 3, 2, 2, 2), (4, 4, 4, 3, 3), (5, 4, 4, 4, 4),
        ],
        [
            'ABCDABCDEABCDEE', 'AABABCBCDCEDDEE', 'AABABBCDECCDDEE',
            'AABCABBCDECDDEE', 'ABCADEABCBCDEDE', 'ACEBADCBEABCDDE',
            'AEBCADBEABCCDDE', 'ADEBCADEBACBCDE', 'FAFFBCDEAABBCCDDEE',
            'AAABCDEBCDBCDEE', 'ABECDABCEDABCDE', 'ABCDAEBCABDCEDE',
            'ADEBCADEBCABCDE', 'FEFBACFDEABABCCDDE',
        ],
    ),
    4: (
        [
            (1, 1, 0, 0, 0), (2, 2, 1, 1, 1), (2, 2, 2, 1, 1),
        ],
        [
            'AAABBBCCDECDDEE', 'AAABBBCDCCDEDEE', 'AAABCBBCCDDEDEE',
            'AAABCBDEBCDECDE', 'AAABCDBBCCDEDEE', 'AABCABCDBCDEDEE',
            'AABABBCCCDEDDEE',
        ],
    ),
    5: (
        [
            (1, 1, 0, 0, 0), (1, 1, 1, 1, 1), (2, 2, 1, 0, 0),
            (2, 2, 1, 1, 1), (2, 2, 2, 1, 1),
        ],
        [
            'AABABCBCCDDEDEE', 'AAABCBBCDCEDDEE', 'AAABCDBBCECDDEE',
            'AABABBCCDECDDEE', 'AABCABCBCDDDEEE', 'AAABCDEBBCCDEDE',
            'AAABCBDECBCDDEE',
        ],
    ),
    6: (
        [
            (1, 1, 0, 0, 0), (1, 1, 1, 0, 0), (1, 1, 1, 1, 0),
            (1, 1, 1, 1, 1), (2, 1, 1, 1, 1), (2, 2, 1, 1, 0),
            (2, 2, 1, 1, 1), (2, 2, 2, 1, 1), (3, 3, 2, 2, 2),
            (4, 4, 4, 3, 3), (5, 5, 5, 5, 4),
        ],
        [
            'AAABCDBBCDECDEE', 'AAABBCDEBCCDDEE', 'AABABBCCCDEDDEE',
            'AABABBCCDCDEDEE', 'AAABCDBBCEDCDEE', 'AABABCBCCDDDEEE',
            'AAABCBCDEBCDDEE', 'AAABCDBEBCDCDEE', 'AAABCDEBBCDCDEE',
            'AABCDEABCDEBCDE', 'ABCADEBACBDECDE', 'ABCADEBCABDECDE',
            'ABCDAEBCDABECDE', 'ABCDEABCDEABCDE', 'AABCABCBCDDEDEE',
            'AAABCBDCBCDDEEE', 'AAABCDBCBCDDEEE',
        ],
    ),
    7: (
        [
            (1, 1, 0, 0, 0), (1, 1, 1, 1, 1), (2, 2, 1, 0, 0),
            (2, 2, 1, 1, 0), (2, 2, 1, 1, 1), (2, 2, 2, 1, 0),
            (2, 2, 2, 1, 1), (2, 2, 2, 2, 1),
        ],
        [
            'ABCABDEABCCDDEE', 'AAABCBCDEBCDDEE', 'AAABCDBCDBCDEEE',
            'AAABCBDECBCDDEE', 'AAABCBDCBCDEDEE', 'AABCABCBCDDEDEE',
            'AABABBCCDECDDEE', 'AABABBCDCCDDEEE', 'AAABCDEBCDBCEDE',
            'AAABBCDBCECDDEE', 'AAABCDEBCBDECDE', 'AAABCDBBCCDEDEE',
        ],
    ),
    8: (
        [
            (1, 1, 0, 0, 0), (1, 1, 1, 1, 0), (1, 1, 1, 1, 1),
            (2, 2, 1, 0, 0), (2, 2, 1, 1, 0), (2, 2, 1, 1, 1),
            (2, 2, 2, 1, 1), (2, 2, 2, 2, 1),
        ],
        [
            'AABABBCDCCDDEEE', 'AABABBCCDECDDEE', 'ABCABCDEABCDDEE',
            'AAABCBCDBCDDEEE', 'AAABCDBCDEBCDEE', 'AAABBCDBECDCDEE',
            'AAABCDBECDBCDEE', 'AAABCDBECBDCEDE', 'AAABCDEBBCDECDE',
            'AABCABBCCDDEDEE', 'AABCABBCDCDDEEE',
        ],
    ),
    9: (
        [
            (1, 1, 0, 0, 0), (1, 1, 1, 0, 0), (1, 1, 1, 1, 0),
            (1, 1, 1, 1, 1), (2, 2, 1, 1, 1), (2, 2, 2, 1, 1),
            (2, 2, 2, 2, 1),
        ],
        [
            'AABCABBCDCDDEEE', 'AABABCBCCDDDEEE', 'AABCABBCCDEDDEE',
            'AABABBCCDECDDEE', 'AABABBCDCCDDEEE', 'AAABCDBCDBCDEEE',
            'ABCDABCDEABCDEE', 'AAABCDBCEDBCDEE', 'AAABBCDEBCDECDE',
            'AAABCDEBCDEBCDE',
        ],
    ),
    10: (
        [
            (1, 1, 0, 0, 0), (1, 1, 1, 1, 0), (1, 1, 1, 1, 1),
            (2, 2, 1, 1, 1), (2, 2, 2, 1, 1), (2, 2, 2, 2, 1),
        ],
        [
            'AAABCDBCEDBCDEE', 'AAABCBBCCDEDDEE', 'AABCABCDBCDDEEE',
            'AABABCBCCDEDDEE', 'AABABBCCDECDDEE', 'AAABCDEBBCDECDE',
            'AABCABBCCDEDDEE', 'AABCDABBCDCDEEE', 'ABCDEABCDEABCDE',
            'AAABCDEBCDEBCDE',
        ],
    ),
    11: (
        [
            (1, 1, 0, 0, 0), (1, 1, 1, 1, 0), (2, 2, 1, 1, 1),
            (2, 2, 2, 1, 1), (2, 2, 2, 2, 1),
        ],
        [
            'AABABBCCDECDDEE', 'AABACBBCCDDEDEE', 'AAABCBBDECCDDEE',
            'AABCABBCDCDEDEE', 'AAABCDEBCDEBCDE', 'AABCABBCCDEDDEE',
            'AABCABDCBCDDEEE', 'AAABBCDEBCCDDEE', 'AABCDABBCDCDEEE',
            'ABACABBCCDDDEEE', 'AAABCDBBCEDCDEE',
        ],
    ),
    12: (
        [
            (1, 1, 0, 0, 0), (1, 1, 1, 1, 1), (2, 2, 1, 1, 1),
            (2, 2, 2, 1, 1), (2, 2, 2, 2, 1),
        ],
        [
            'AABACBBCCDDDEEE', 'AABCABBCDCDEDEE', 'ABACABBCCDDDEEE',
            'AABABBCCDECDDEE', 'AABCABBCCDEDDEE', 'AABCABDCBCDDEEE',
            'AAABCDBBCCDDEEE', 'AABCDABBCDCDEEE', 'AAABCDBBCCEDDEE',
            'AAABCBDBECCDDEE', 'AAABCDEBBCDECDE',
        ],
    ),
    13: (
        [
            (1, 1, 0, 0, 0), (1, 1, 1, 0, 0), (1, 1, 1, 1, 1),
            (2, 2, 1, 1, 1), (2, 2, 2, 1, 1), (2, 2, 2, 2, 1),
        ],
        [
            'AABABBCCDECDDEE', 'ABACABBCCDDDEEE', 'AABACBBCCDDDEEE',
            'AABCABBCCDEDDEE', 'AABCABBCDCDEDEE', 'AAABCDBBCCDDEEE',
            'AABCABDCBCDDEEE', 'AABCDABBCDCDEEE', 'AAABCDEBBCCDEDE',
        ],
    ),
    14: (
        [
            (1, 1, 0, 0, 0), (1, 1, 1, 0, 0), (1, 1, 1, 1, 1),
            (2, 2, 1, 1, 1), (2, 2, 2, 1, 1), (2, 2, 2, 2, 1),
        ],
        [
            'ABACABBCCDDDEEE', 'AABCABDCBCDDEEE', 'AABACBBCCDDDEEE',
            'AABCDABBCDCDEEE', 'AABABBCCDECDDEE', 'AABCABBCDCDEDEE',
            'AABCADBCBCDDEEE', 'AABCABBCCDEDDEE', 'AAABCDEBBCCDDEE',
        ],
    ),
}
