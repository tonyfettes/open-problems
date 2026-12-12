// Literal certificates for four small single-three prefixes.
const records={
  "3,4,5": {
    "kind": "periodic",
    "w": "ACAB*ACBABCA*B",
    "D": 28
  },
  "3,4,5,10": {
    "kind": "finite",
    "padding": [],
    "w": "AABACABCADBACABACABDACBBCBBCDBCCCDDDDDDD"
  },
  "3,4,5,11": {
    "kind": "finite",
    "padding": [],
    "w": "AABACABCABDACBAABCABADCBBCBBCDCCCDDDDDDD"
  },
  "3,4,5,12": {
    "kind": "finite",
    "padding": [],
    "w": "AABACABACABDACBAABCABCDBCBBCBCCDCDDDDDDD"
  },
  "3,4,5,13": {
    "kind": "finite",
    "padding": [],
    "w": "AABACABACABDACBAABCABCBDBCBBCCCCDDDDDDDD"
  },
  "3,4,5,14": {
    "kind": "finite",
    "padding": [
      35
    ],
    "w": "AABACABACABCADBACABACBBCBDBCBCCECDDDDDDDDEEEEEEEEE"
  },
  "3,4,5,15": {
    "kind": "finite",
    "padding": [
      30
    ],
    "w": "AABACABACABCABDACBAABCBBCBBCDECCCDDDDDDDDEEEEEEEEE"
  },
  "3,4,5,16": {
    "kind": "finite",
    "padding": [
      27
    ],
    "w": "AABACABACABACABDACBABCBBCEBCBDCCCDDDDDEDDDEEEEEEEE"
  },
  "3,4,5,17": {
    "kind": "finite",
    "padding": [
      25,
      49
    ],
    "w": "AABACABACABACABDACBABCBEBCBBCDCCCDEFDDDDDDDEEEEEEEEFFFFFFFFF"
  },
  "3,4,5,18": {
    "kind": "finite",
    "padding": [
      23,
      45
    ],
    "w": "AABACABACABACABCADBACBEBCBBCBCCCDFEDDDDDDEDDEEEEEEEFFFFFFFFF"
  },
  "3,4,5,19": {
    "kind": "finite",
    "padding": [
      22,
      43
    ],
    "w": "AABACABACABACABCADBACEBCBBCBBCCCDFEDDDDEDDDDEEEEEEEFFFFFFFFF"
  },
  "3,4,5,20": {
    "kind": "finite",
    "padding": [
      20,
      40,
      60
    ],
    "w": "AABACABACABCADBACABEACBBCBBCBCDCCEFDEDEDEDGEDEDEDEDEFFFFFFFFFGGGGGGGGG"
  },
  "3,4,5,21": {
    "kind": "finite",
    "padding": [
      21,
      39,
      58
    ],
    "w": "AABACABACABACABACABDECBBCBBCBCCCFDEDEDEGDEDEDEDEDEDEFFFFFFFFGFGGGGGGGG"
  },
  "3,4,5,22": {
    "kind": "finite",
    "padding": [
      22,
      37,
      55
    ],
    "w": "AABACABACABACABACABCDEBCBBCBBCCCFDEGDEDEDEDEDEDEDEFDEFFGFFFFFFGGGGGGGG"
  },
  "3,4,5,23": {
    "kind": "finite",
    "padding": [
      23,
      36,
      54
    ],
    "w": "AABACABACABACABACABCBDEBCBBCBCCCFDEGDEDEDEDEDEDEFDEDEFFGFFFFFFGGGGGGGG"
  },
  "3,4,5,24": {
    "kind": "finite",
    "padding": [
      24,
      35,
      52,
      69
    ],
    "w": "AABACABACABACABACABCBDEBCBBCBCCFCDEGDEDEDEDEDFEDHEDEDEFGFFFFFFFGGGGHGGGGHHHHHHHH"
  },
  "3,4,5,25": {
    "kind": "finite",
    "padding": [
      25,
      34,
      50,
      67
    ],
    "w": "AABACABACABACABACABCBBCDEBCBBCFCCDEGDEDEDEFDEHDEDEDEDEFGFFFFFFFGHGGGGGGGHHHHHHHH"
  },
  "3,4,5,26": {
    "kind": "finite",
    "padding": [
      26,
      33,
      49,
      65
    ],
    "w": "AABACABACABACABACABCBBCBDEBCBCFCCGDEDEDEFDHEDEDEDEFDEDEGFFFFFFFGHGGGGGGGHHHHHHHH"
  },
  "3,4,5,27": {
    "kind": "finite",
    "padding": [
      27,
      32,
      48,
      64,
      80
    ],
    "w": "AABACABACABACABACABCBBCBDEBCBFCCCGDEDFEDHEDEDFEDEDEDEFDEIGFFFFFFHGGGGGGGGHIHHHHHHHIIIIIIII"
  },
  "3,4,6": {
    "kind": "periodic",
    "w": "ACAB*ACBA*ABCA*B",
    "D": 22
  },
  "3,4,6,8": {
    "kind": "finite",
    "padding": [],
    "w": "ABACBADBACBADBACBADBACBADBACBDCCDCCDCDDD"
  },
  "3,4,6,9": {
    "kind": "finite",
    "padding": [],
    "w": "AAABACBADABCAABDACBABCBDBCBBCDCCDCCDDDDD"
  },
  "3,4,6,10": {
    "kind": "finite",
    "padding": [
      30
    ],
    "w": "AABACABDABCABABCADBACABBCBDBECCCDCCDDDDDDEEEEEEEEE"
  },
  "3,4,6,11": {
    "kind": "finite",
    "padding": [
      24,
      48
    ],
    "w": "AABACABCABDABCABAABCADBECBBBCDCCCCDDDDEFDDDEEEEEEEEFFFFFFFFF"
  },
  "3,4,6,12": {
    "kind": "finite",
    "padding": [
      20,
      40,
      60
    ],
    "w": "ABACBABACBADBACBAEBACBADBACBCCDCECFCDDDDDEDDGEEEEEEEFFFFFFFFFGGGGGGGGG"
  },
  "3,4,6,13": {
    "kind": "finite",
    "padding": [
      18,
      36,
      54
    ],
    "w": "ABACBABACBADBACBAEBACBADBACBCCFECDCCDEDDDGDEDDEEEFEEEFFFFFFFGFGGGGGGGG"
  },
  "3,4,6,14": {
    "kind": "finite",
    "padding": [
      17,
      33,
      49,
      65
    ],
    "w": "AABACABACABDABCAEBACABBCDBBCBFCECCDCDEGDDDEDDDEFEHEEEEFFGFFFFFFGGGGHGGGGHHHHHHHH"
  },
  "3,4,6,15": {
    "kind": "finite",
    "padding": [
      15,
      30,
      45,
      60,
      75,
      90
    ],
    "w": "AABACABDABCABEABCABCABDABCBEFBCCCDCCEGDEDEDEDEFDHEDEDEIFGFFFFJFFFGHGGGGGGGHIHHHHHHHIJIIIIIIIJJJJJJJJ"
  },
  "3,4,6,16": {
    "kind": "finite",
    "padding": [
      16,
      29,
      43,
      57,
      71,
      85,
      99
    ],
    "w": "AABACABCABDABCAEBACABABCBDBFCBECCCCDGEDEDEDFHEDEDEDEDEIFGFJFFFFFFKGHGGGGGGGHIHHHHHHHJIIIIIIIIKJJJJJJJJKKKKKKKK"
  },
  "3,4,6,17": {
    "kind": "finite",
    "padding": [
      17,
      27,
      41,
      54,
      68,
      81,
      94,
      108
    ],
    "w": "AABACABACABDABCAEBACABBCBFBDCBECCCCGDEFDHEDEDEDEDEDFEDIEGFJFFFFFFKHGLGGGGGGGHIHHHHHHHJIIIIIIIKIJJLJJJJJJKKKKKKKKLLLLLLLL"
  },
  "3,4,6,18": {
    "kind": "finite",
    "padding": [
      18,
      26,
      39,
      52,
      65,
      78,
      90,
      103,
      116,
      129
    ],
    "w": "AABACABAACBADABCAEBACBBFBCBBDCCECCGCDEFHDEDEDEDEDFIEDEDEGFJFFFFFFKHGLGGGGGGGIMHNHHHHHHJHIIIIKIIIIJLJJJJJJJKMKKKKKLKKNLLLLLMLLMMMMMMNMNNNNNNN"
  },
  "3,4,6,19": {
    "kind": "finite",
    "padding": [
      19,
      25,
      38,
      50,
      62,
      75,
      87,
      100,
      112,
      124,
      137,
      149
    ],
    "w": "AABACABAABCABDABCAEBACBFBCBBCDCCCEGCDFHEDEDEDIEFDEDEDEDEFGJFFFFKFHFGLGGIGGGMGGHNHHHHHIJHOHIPKIIIIIIJLJJJJJKJJMKKKKKLKKNLLLLMLLLOMMPMNMMMMNNNNNONNOPOOOOOOPPPPPPP"
  },
  "3,4,6,20": {
    "kind": "periodic",
    "w": "ACAB*ACBADABCA*B",
    "D": 26
  },
  "3,4,6,20,20": {
    "kind": "finite",
    "padding": [
      30,
      60
    ],
    "w": "AABACABAABCABAACBADEBCBBBCBFCCCCCDEDEDEDFEDGEDEDEDEDEFFFFFFFFGGGGGGGGG"
  },
  "3,4,6,20,21": {
    "kind": "finite",
    "padding": [
      28,
      56
    ],
    "w": "AABACABAABCABAABCABDEBCBBFBCCCCCCDEDFDEGDEDDEDFDEDEEEEFFFFFFFGGGGGGGGG"
  },
  "3,4,6,20,22": {
    "kind": "finite",
    "padding": [
      27,
      53
    ],
    "w": "AABACABAABCABAABCABDEBCBFBCBCCCCCDEFGDEDDDEDFDEDDEEFEEEFFFFFFGGGGGGGGG"
  },
  "3,4,6,20,23": {
    "kind": "finite",
    "padding": [
      26,
      51
    ],
    "w": "AABACABAABCABAABCABDBCEBFBCBCCCCCDEFGDDEDDDFDEDDEFEEEEFEFFFFFGGGGGGGGG"
  },
  "3,4,6,20,24": {
    "kind": "finite",
    "padding": [
      24,
      48
    ],
    "w": "AABACABAABCABAABCABDBCEFBCBBCCCCCDEFGDDDEDFDDDEDFEFEFEFEFEFEFGGGGGGGGG"
  },
  "3,4,6,20,25": {
    "kind": "finite",
    "padding": [
      25,
      47,
      70
    ],
    "w": "AABACABAABCABAABCABDBCBEFBCBCCCCCDGEFDDDDDEDFDDEFHEFEFEFEFEGFEFGGGGGGGGHHHHHHHHH"
  },
  "3,4,6,21": {
    "kind": "periodic",
    "w": "ACAB*ACBADABCA*B",
    "D": 32
  },
  "3,4,6,21,21": {
    "kind": "finite",
    "padding": [
      27,
      53
    ],
    "w": "AABACABAABCABAABCABDEBCBFBCBCCCCCDEFGDEDEDEDFEDEDEDEDFEFFFFFFGGGGGGGGG"
  },
  "3,4,6,21,22": {
    "kind": "finite",
    "padding": [
      25,
      50
    ],
    "w": "AABACABAABCABAABCABDEBCFBBCBCCCCCDEFGDEDDEFDEDDEDFDEEEFEFFFFFGGGGGGGGG"
  },
  "3,4,6,21,23": {
    "kind": "finite",
    "padding": [
      24,
      48
    ],
    "w": "AABACABAABCABAABCABDBCEFBCBBCCCCCDEFGDEDFDEDDFDEDDFEEFEEFEFFFGGGGGGGGG"
  },
  "3,4,6,21,24": {
    "kind": "finite",
    "padding": [
      24,
      46,
      69
    ],
    "w": "AABACABAABCABAABCABDBCEFBCBBCCCCCDGEFDDDEDFDDEDFDHEFEFEFEFEGFEFGGGGGGGGHHHHHHHHH"
  },
  "3,4,6,21,25": {
    "kind": "finite",
    "padding": [
      25,
      44,
      66
    ],
    "w": "AABACABAABCABAABCABDBCBEFBCBCCCCCDGEFDDDDEDFDDHDEFEFEFEFGEFEFEFGGGGGGGHGHHHHHHHH"
  },
  "3,4,6,21,26": {
    "kind": "finite",
    "padding": [
      26,
      43,
      64
    ],
    "w": "AABACABAABCABAABCABDBCBEFBCBCCCCCDGEFDDDDDEDFHDDEFEFEFGEFEFEFEFGGGGGHGGGHHHHHHHH"
  },
  "3,4,6,21,27": {
    "kind": "finite",
    "padding": [
      27,
      42,
      62
    ],
    "w": "AABACABAABCABAABCABDBCBBEFBCCCCCCDGEFDDDDDHDEFDDEFEFGEFEFEFEFEFGHGGGGGGGHHHHHHHH"
  },
  "3,4,6,21,28": {
    "kind": "finite",
    "padding": [
      28,
      40,
      60,
      80
    ],
    "w": "AABACABAABCABAABCABDBCBBBCEFCCCCCGDEDFDDHDDDEDFDEGFEFEIFEFEFEFEFGHGGGGGGGHHHIHHHHHIIIIIIII"
  },
  "3,4,6,21,29": {
    "kind": "finite",
    "padding": [
      29,
      40,
      59,
      79
    ],
    "w": "AABACABAABCABAABCABDBCBBBCEFCCCCCGDDEDFDHDDDDDEFGEFEIFEFEFEFEFGEFHGGGGGGGHIHHHHHHHIIIIIIII"
  },
  "3,4,6,21,30": {
    "kind": "finite",
    "padding": [
      30,
      39,
      58,
      77
    ],
    "w": "AABACABAABCABAABCABDBCBBBCEFCCCCCGDDDEDFHDDDDDEFGEIFEFEFEFEFGEFEFHGGGGGGGHIHHHHHHHIIIIIIII"
  },
  "3,4,6,21,31": {
    "kind": "finite",
    "padding": [
      31,
      38,
      57,
      75
    ],
    "w": "AABACABAABCABAABCABDBCBBBCEFCCCCCGDDDHDEFDDDDDEFGIEFEFEFEFGEFEFEFHGGGGGGGHIHHHHHHHIIIIIIII"
  },
  "3,4,8": {
    "kind": "periodic",
    "w": "A*ABCA*B",
    "D": 13
  },
  "3,4,8,8": {
    "kind": "finite",
    "padding": [
      20,
      40,
      60
    ],
    "w": "AABABCADBAABCABDABEACBADBBCBDCDCDECFDCDCDCDEGEEEEEEEFFFFFFFFFGGGGGGGGG"
  },
  "3,4,8,9": {
    "kind": "finite",
    "padding": [
      16,
      32,
      47,
      63,
      79
    ],
    "w": "AABAABCADBABCABEADBACABBDBCBEFDCCDCCDCECDGDDDEEFEHEEEEIFFFGFFFFFGGGHGGGGGHIHHHHHHHIIIIIIII"
  },
  "3,4,8,10": {
    "kind": "finite",
    "padding": [
      14,
      27,
      40,
      54,
      67,
      80,
      94,
      107,
      120
    ],
    "w": "AABAABCABDABEACBAABDABCBEFBDBCCDCEGCDCCCDEDDFDHDEEEEEEIFGJFFFFFFFKGHGLGGGGGGMHIHHHHHHJHIIIIIIIKIJJLJJJJJJKMKKKKKKLKLLLLLLMLMMMMMMM"
  },
  "3,4,8,11": {
    "kind": "periodic",
    "w": "ACABDA*B",
    "D": 24
  },
  "3,4,8,11,12": {
    "kind": "finite",
    "padding": [],
    "w": "AABAABCABDAEBACABAABDCBEBBBCDCECCDCCECDEDDEDDEDEEE"
  },
  "3,4,8,11,13": {
    "kind": "finite",
    "padding": [],
    "w": "AABAABACABDAEBACABABDBCBEBBCDCCECDCCCDEDDDEDDEEEEE"
  },
  "3,4,8,11,14": {
    "kind": "finite",
    "padding": [],
    "w": "AABAABACABDABEACBAABDBCBBEBCDCCCCDECCDDEDDDDEEEEEE"
  },
  "3,4,8,11,15": {
    "kind": "finite",
    "padding": [],
    "w": "AABAABACABDABEACBAABDBCBBBECDCCCCDCECDDDDEDDEEEEEE"
  },
  "3,4,8,11,16": {
    "kind": "finite",
    "padding": [
      47
    ],
    "w": "AABAABACABDABCAEBAABCDBBBBCEDCCCCDCCEDFDDDDEDEEEEEEFFFFFFFFF"
  },
  "3,4,8,11,17": {
    "kind": "finite",
    "padding": [
      40
    ],
    "w": "AAABACABADABCABAEABCDBBBCBBDCECFDCCCCDEDDDDDEEEEEEEFFFFFFFFF"
  },
  "3,4,8,11,18": {
    "kind": "finite",
    "padding": [
      36
    ],
    "w": "AABAABACABDABACABEABDCBBBBCDCEFCDCCCCDEDDDDDEEEEEEFEFFFFFFFF"
  },
  "3,4,8,11,19": {
    "kind": "finite",
    "padding": [
      32
    ],
    "w": "AABAABACABDABACABAEBDCBBBBCDFCCECDCCCDDDDEDDEFEEEEEEFFFFFFFF"
  },
  "3,4,8,11,20": {
    "kind": "finite",
    "padding": [
      30,
      59
    ],
    "w": "AABAABACABDABACABAEBDCBBBBCFDCCCECDCCDDDDDDEFGEEEEEEEFFFFFFFFGGGGGGGGG"
  },
  "3,4,8,11,21": {
    "kind": "finite",
    "padding": [
      28,
      55
    ],
    "w": "AABAABACABDABACABABEDBCBBFBCDCCCCDCECDDDDDDFGEEEEEEEFEFFFFFFFGGGGGGGGG"
  },
  "3,4,8,11,22": {
    "kind": "finite",
    "padding": [
      26,
      52
    ],
    "w": "AABAABACABDABACABABDEBCBFBBCDCCCCDCCEDDDDFDGDEEFEEEEEFEFFFFFFGGGGGGGGG"
  },
  "3,4,8,11,23": {
    "kind": "finite",
    "padding": [
      25,
      50
    ],
    "w": "AABAABACABDABACABABDBCEBFBBCDCCCCDCCDEDDFGDDDEFEEEFEEEFEFFFFFGGGGGGGGG"
  },
  "3,4,8,12": {
    "kind": "periodic",
    "w": "ACABDA*B",
    "D": 40
  },
  "3,4,8,12,12": {
    "kind": "finite",
    "padding": [],
    "w": "AABAABCABDAEBACABAABDCBEBBBCDCECCCDCECDEDEDEDEDEDE"
  },
  "3,4,8,12,13": {
    "kind": "finite",
    "padding": [],
    "w": "AABABACABDAEBACABABADBCEBBCBDCECCCCDCEDEEDDEDEDEDE"
  },
  "3,4,8,12,14": {
    "kind": "finite",
    "padding": [
      50
    ],
    "w": "AABAABACABDABEACBAABDBCBBEBCDCCCCECDCDEDFDEDDDEEEEEFFFFFFFFF"
  },
  "3,4,8,12,15": {
    "kind": "finite",
    "padding": [
      40
    ],
    "w": "AABAABACABDABEACBAABDBCBBBECDCCCCFCDECDDDEDDDEEEEEEFFFFFFFFF"
  },
  "3,4,8,12,16": {
    "kind": "finite",
    "padding": [
      35
    ],
    "w": "AABAABACABDABCAEBAABCDBBBBCEDCFCCCDCCEDDDDDEDEEEEEEFFFFFFFFF"
  },
  "3,4,8,12,17": {
    "kind": "finite",
    "padding": [
      31
    ],
    "w": "ABABACBABADBACBAEBACBADBACBFECDCCCCDCEDDDDDEDFEEEEEEFFFFFFFF"
  },
  "3,4,8,12,18": {
    "kind": "finite",
    "padding": [
      28,
      56
    ],
    "w": "ABABACBABADBACBAEBACBADBAFCBEDCCCCDCCEDDDDFDGEDEEEEEEFFFFFFFFGGGGGGGGG"
  },
  "3,4,8,12,19": {
    "kind": "finite",
    "padding": [
      26,
      52
    ],
    "w": "AABAABACABADABACABEBBCDBFBBCDCCECCDCCDDDEFDGDDEEEEFEEEFFFFFFFGGGGGGGGG"
  },
  "3,4,8,12,20": {
    "kind": "finite",
    "padding": [
      24,
      48
    ],
    "w": "AABAABACABADABACABEBBCDFBBBCDCCCECDCCDFGDDEDDDEFEEEEEFEFFFFFFGGGGGGGGG"
  },
  "3,4,8,12,21": {
    "kind": "finite",
    "padding": [
      23,
      46,
      69
    ],
    "w": "AABAABACABADABACABEBFBCDBBBCCDCCCECDCFGDDDDDEDFEEHEFEEEFEFFFFFGGGGGGGGGHHHHHHHHH"
  },
  "3,4,8,12,22": {
    "kind": "finite",
    "padding": [
      22,
      44,
      65
    ],
    "w": "AABAABACABADABACABBEFBCDBBBCCDCCCCCDEFGDDDDDDEFHEFEFEFEFEFEFEFGGGGGGGGHGHHHHHHHH"
  },
  "3,4,8,12,23": {
    "kind": "finite",
    "padding": [
      23,
      42,
      63
    ],
    "w": "AABAABACABADABACABBEBFCDBBBCCDCCCCCDGEFDDDDDDEFHEFEFEFEFEFGEFEFGGGGGGGHGHHHHHHHH"
  },
  "3,4,8,12,24": {
    "kind": "finite",
    "padding": [
      24,
      40,
      60,
      80
    ],
    "w": "AABAABACABADABACABBCBDEFBCBBCDCCCGCDCEDFDDDDDHEFEFEFGEFEFEIFEFEFGGGHGGGGGHHHHHHHIHIIIIIIII"
  },
  "3,4,8,12,25": {
    "kind": "finite",
    "padding": [
      25,
      39,
      59,
      78
    ],
    "w": "AABAABACABADABACABBBCBDEFBCBCDCCGCCDCDEDFDDDDHEFEGFEFEFIEFEFEFEFGGGHGGGGGHHHIHHHHHIIIIIIII"
  },
  "3,4,8,12,26": {
    "kind": "finite",
    "padding": [
      26,
      38,
      57,
      76
    ],
    "w": "AABAABACABADABACABBBBCDBEFBCDCCGCCDCCDDDEDFDDHEFGEFEIFEFEFEFEFEGFGHGGGGGGHIHHHHHHHIIIIIIII"
  },
  "3,4,8,12,27": {
    "kind": "finite",
    "padding": [
      27,
      37,
      55,
      74
    ],
    "w": "AABAABACABADABACABBBBCDBEFBCDCGCCCDCCDDDDEDFDHGEFIEFEFEFEFEGFEFEFGHGGGGGGHIHHHHHHHIIIIIIII"
  },
  "3,4,8,12,28": {
    "kind": "finite",
    "padding": [
      28,
      36,
      54,
      72,
      90
    ],
    "w": "AABAABACABADABACABBBBCDBBEFCDCGCCCDCCDDDDDDEHFGEIFEFEFEFEGFEFEFEJFGHGGGGGGIHHHHHHHHIJIIIIIIIJJJJJJJJ"
  },
  "3,4,8,12,29": {
    "kind": "finite",
    "padding": [
      29,
      35,
      53,
      70,
      88
    ],
    "w": "AABAABACABADABACABBBBCDBBEFCDGCCCCDCCDDDDDHDEFGIEFEFEFEGFEFEFJEFGEFHGGGGGGIHHHHHHHHIJIIIIIIIJJJJJJJJ"
  },
  "3,4,8,12,30": {
    "kind": "finite",
    "padding": [
      30,
      35,
      52,
      69,
      86
    ],
    "w": "AABAABACABADABACABBBBCDBBCEFCDGCCCCDCDDDDHDDEFGIEFEFEFGEFEJFEFGEFEHFGGGGGGIHHHHHHHHIJIIIIIIIJJJJJJJJ"
  },
  "3,4,8,12,31": {
    "kind": "finite",
    "padding": [
      31,
      34,
      51,
      68,
      85
    ],
    "w": "AABAABACABADABACABBBBCDBBCEFCGDCCCCCDDDDHDDDEFGIEFEFGEFEJFEGFEFHEFGEFGGGGGHIHHHHHHHJIIIIIIIIJJJJJJJJ"
  },
  "3,4,8,12,32": {
    "kind": "finite",
    "padding": [
      32,
      34,
      50,
      67,
      83,
      100
    ],
    "w": "AABAABACABADABACABBBBCDBBCEFCGDCCCCCDDDHDDDDEFGIEFEGFEJFEGFEHFEGFEFEGFKGGGGHIHHHHHHHJIIIIIIIIJKJJJJJJJKKKKKKKK"
  },
  "3,4,8,12,33": {
    "kind": "finite",
    "padding": [
      33,
      33,
      49,
      66,
      82,
      98
    ],
    "w": "AABAABACABADABACABBBBCDBBCEFGCDCCCCCDDHDDDDDEFGIEFGEJFGEFGHEFGEFGEFGKEFGEFGHIHHHHHHHJIIIIIIIIJKJJJJJJJKKKKKKKK"
  },
  "3,4,8,12,34": {
    "kind": "finite",
    "padding": [
      34,
      34,
      49,
      65,
      81,
      97
    ],
    "w": "AABAABACABADABACABBBBCDBBCCEFGCDCCCCDDHDDDDDEFGIEFGJEFGEFHGEFGEFGEKFGEFGEFGHIHHHHHHHJIIIIIIIIKJJJJJJJJKKKKKKKK"
  },
  "3,4,8,12,35": {
    "kind": "finite",
    "padding": [
      35,
      35,
      48,
      64,
      80,
      96
    ],
    "w": "AABAABACABADABACABBBBCDBBCCCDEFGCCDCCDHDDDDDIEFGJEFGEFGHEFGEFGEFKGEFGEFGHEFGIHHHHHJHHIIIIIIIIKJJJJJJJJKKKKKKKK"
  },
  "3,4,8,12,36": {
    "kind": "finite",
    "padding": [
      36,
      36,
      47,
      63,
      79,
      94,
      110
    ],
    "w": "AABAABACABADABACABBBBCDBBCCCDCEFGCDCCDHDDDDDIEFGJEFGEHFGEFGEFKGEFGEFHGEFGEFIGLHHHHJHHHIIIIIIIIKJJJJJJJJLKKKKKKKKLLLLLLLL"
  },
  "3,4,8,12,37": {
    "kind": "finite",
    "padding": [
      37,
      37,
      47,
      62,
      78,
      93,
      109
    ],
    "w": "AABAABACABADABACABBBBCDBBCCCDCEFGCDCCDHDDDDDIEFGJEFGHEFGEFGKEFGEFGHEFGEFGIEFLGHHHJHHHHIIIIIIKIIJJJJJJJJKLKKKKKKKLLLLLLLL"
  },
  "3,4,8,12,38": {
    "kind": "finite",
    "padding": [
      38,
      38,
      46,
      62,
      77,
      92,
      108
    ],
    "w": "AABAABACABADABACABBBBCDBBCCCDCCEFGCDCHDDDDDDIEFGJEHFGEFGEKFGEFHGEFGEFGEFIGLEHFGHHJHHHHIIIKIIIIIJJJJJJJJKLKKKKKKKLLLLLLLL"
  },
  "3,4,8,12,39": {
    "kind": "finite",
    "padding": [
      39,
      39,
      46,
      61,
      76,
      91,
      107
    ],
    "w": "AABAABACABADABACABBBBCDBBCCCDCCCEFGCDHDDDDDDIEFGJHEFGEFKGEFGHEFGEFGEFGIEHLFGEFGHJHHHHHIKIIIIIIIJJJJJJJJKLKKKKKKKLLLLLLLL"
  },
  "3,5,5": {
    "kind": "periodic",
    "w": "ABCA*BAC*",
    "D": 14
  },
  "3,5,5,7": {
    "kind": "finite",
    "padding": [],
    "w": "AABCADBACABDACBADCABACDABCDBCBDCBCDBCDDD"
  },
  "3,5,5,8": {
    "kind": "finite",
    "padding": [
      40
    ],
    "w": "AABCADBACABADCABACADBACBDCBCBDCBCBDCEDDDDEEEEEEEEE"
  },
  "3,5,5,9": {
    "kind": "finite",
    "padding": [
      26
    ],
    "w": "AABCABADCABACABDACBACABDECBCBDCBCBCDDDDDDEEEEEEEEE"
  },
  "3,5,5,10": {
    "kind": "finite",
    "padding": [
      20,
      40,
      60
    ],
    "w": "AAABCABACDABACADBACEABCDBCBCBCBDCBCEFDDDDDDEGEEEEEEEFFFFFFFFFGGGGGGGGG"
  },
  "3,5,5,11": {
    "kind": "finite",
    "padding": [
      17,
      34,
      51,
      68
    ],
    "w": "AAABCAABACDABACAEBACDBCBCBCBCDBCEFBCDDDDEDGDDEEEEEEEFHFFFFFFFGFGGGGGGGGHHHHHHHHH"
  },
  "3,5,5,12": {
    "kind": "finite",
    "padding": [
      15,
      30,
      45,
      60,
      75,
      90
    ],
    "w": "AAABCAABCADBACEABACABDCBCBCEFBCDBCBCEDGDDEDDDDEFHEEEEEIFGFFFFJFFFGHGGGGGGGHIHHHHHHHIJIIIIIIIJJJJJJJJ"
  },
  "3,5,5,13": {
    "kind": "finite",
    "padding": [
      14,
      28,
      42,
      55,
      69,
      83,
      96,
      110
    ],
    "w": "AAABCABADCABAECABACABDCBCEFBCBCBDCBCEGDEDDEDFHDEDDEEEEIFGJFFFFFFFKGHGLGGGGGGHIHHHHHHHJIIIIIIIIKJJJLJJJJJKKKKKKKKLLLLLLLL"
  }
};
const CAP=[53n,60n], BACKEND=[37n,42n];
const ok=(c,m)=>{if(!c)throw Error(m);};
const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a;};
function subtract([a,b],[c,d]){const n=a*d-b*c,e=b*d,g=gcd(n,e);return [n/g,e/g];}
const densityBudget=core=>core.reduce((r,d)=>subtract(r,[1n,BigInt(d)]),CAP);
const ceil=(a,b)=>(a+b-1n)/b;
const atMost=([a,b],[c,d])=>a*d<=b*c;
const counts={nodes:0,finite:0,periodic:0,stream:0,actualVisits:0,calendarReturns:0,rangeChecks:0,deepest:0,mini:[]};
function auditWord(word, deadlines, cyclic){
 const starts=deadlines.map(()=>[]), idle=[];
 for(let i=0;i<word.length;i++){
  if(word[i]==="*"){idle.push(i);continue;}
  const j=word.charCodeAt(i)-65;
  ok(j>=0&&j<deadlines.length,"label outside core");
  starts[j].push(i+1);
 }
 for(let j=0;j<deadlines.length;j++){
  const A=starts[j],d=deadlines[j];
  if(cyclic){
   ok(A.length>0&&word.length+A[0]-A.at(-1)<=d,"cyclic wrap");
  }else{
   ok(A.length===10&&A[0]<=d,"first deadline/quota");
   counts.actualVisits+=10;counts.calendarReturns+=9;
  }
  for(let i=1;i<A.length;i++)ok(A[i]-A[i-1]<=d,"core return deadline");
 }
 return idle;
}
function checkPeriodic(word,core,D,R){
 const idle=auditWord(word,core,true);
 const F=idle.length,P=word.length,[n,b]=R;
 ok(F>0&&BigInt(F)*BACKEND[0]*b>=BigInt(P)*n*BACKEND[1],"period slope");
 for(let d=D;d<D+P;d++){
  const full=Math.floor(d/P),remain=d%P;
  let tail=F;
  for(let offset=0;offset<P;offset++){
   let free=0;
   for(let j=0;j<remain;j++)free+=Number(word[(offset+j)%P]==="*");
   tail=Math.min(tail,free);
  }
  const v=full*F+tail;
  ok(v>=1&&BigInt(v)*BACKEND[0]*b>=BigInt(d)*n*BACKEND[1],"periodic residue "+[core,d,v]);
  counts.rangeChecks++;
 }
}
const reached=new Set();
function visit(core){
 const key=core.join(","), rec=records[key], R=densityBudget(core),[n,b]=R;
 ok(!reached.has(key)&&rec&&n>=0n,"missing or negative node "+key);
 reached.add(key);counts.nodes++;counts.deepest=Math.max(counts.deepest,core.length);
 if(rec.kind==="finite"){
  counts.finite++;
  const ds=[...core,...rec.padding];
  ok(auditWord(rec.w,ds,false).length===0,"finite word must be compact");
  if(n===0n){ok(rec.padding.length===0,"zero budget padding");return;}
  ok(n*10n<=b,"append block slope");
  const lower=j=>Math.max(core.at(-1),Number(ceil(BigInt(j)*b,n)));
  rec.padding.forEach((d,j)=>ok(d<=lower(j+1),"padding deadline"));
  ok(rec.w.length+1<=lower(rec.padding.length+1),"first appended block");
  // Sortedness can dominate the first bound at small j. Check until the
  // reciprocal bound takes over; then its increments are at least ten.
  let j=rec.padding.length+1;
  while(ceil(BigInt(j)*b,n)<BigInt(core.at(-1))){
   const time=rec.w.length+1+10*(j-rec.padding.length-1);
   ok(time<=lower(j),"append before reciprocal bound takes over");j++;
  }
  ok(rec.w.length+1+10*(j-rec.padding.length-1)<=lower(j),"append at take-over");
  return;
 }
 ok(n>0n,"positive residual for nonfinite node");
 if(rec.kind==="periodic"){
  counts.periodic++;checkPeriodic(rec.w,core,rec.D,R);
 }else{
  ok(rec.kind==="stream","unknown certificate type");counts.stream++;
  const B=rec.w.length-auditWord(rec.w,core,false).length;
  ok(rec.D>B&&BigInt(rec.D-B)*BACKEND[0]*b>=BigInt(rec.D)*n*BACKEND[1],"finite calendar free bound");
 }
 for(let d=Math.max(core.at(-1),Number(ceil(b,n)));d<rec.D;d++)visit([...core,d]);
}
for (const root of ["3,4,5","3,4,6","3,4,8","3,5,5"]) visit(root.split(",").map(Number));ok(reached.size===Object.keys(records).length,"unused records"); console.log(JSON.stringify(counts));
