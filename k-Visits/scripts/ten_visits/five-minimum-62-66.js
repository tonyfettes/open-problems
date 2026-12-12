const {fiveCopyBatch} = require('./verify-rows.cjs');
const {rows, high} = fiveCopyBatch(62, 66, {groupPrefixes: true});
const totals = rows.map(({left, ...counts}) => counts);
const expected = [
  {
    'a': 62,
    'two': 103,
    'threeCases': 67861,
    'three': 1521,
    'fourCases': 715758,
    'four': 7093,
    'deeperNodes': 160214
  },
  {
    'a': 63,
    'two': 62,
    'threeCases': 32050,
    'three': 396,
    'fourCases': 126668,
    'four': 596,
    'deeperNodes': 3561
  },
  {
    'a': 64,
    'two': 97,
    'threeCases': 64859,
    'three': 1278,
    'fourCases': 601288,
    'four': 5251,
    'deeperNodes': 100307
  },
  {
    'a': 65,
    'two': 50,
    'threeCases': 17059,
    'three': 470,
    'fourCases': 80455,
    'four': 1186,
    'deeperNodes': 6823
  },
  {
    'a': 66,
    'two': 92,
    'threeCases': 62497,
    'three': 921,
    'fourCases': 437752,
    'four': 2556,
    'deeperNodes': 22596
  }
];
for (const row of totals)
  if (JSON.stringify(row) !== JSON.stringify(expected[row.a - 62]))
    throw Error('unexpected totals ' + row.a);
if (JSON.stringify(high) !==
    JSON.stringify(
        {input: 15788, remaining: 15788, maxThird: 212, maxRelative: 62, maxGap: 61, maxT: 7}))
  throw Error('unexpected frontier');
console.log(JSON.stringify({totals, high}));
