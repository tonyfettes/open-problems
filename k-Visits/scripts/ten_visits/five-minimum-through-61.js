const {fiveCopyBatch} = require('./verify-rows.cjs');
const {rows, high} = fiveCopyBatch(51, 61, {groupPrefixes: false});
const totals = {
  two: 0,
  threeCases: 0,
  three: 0,
  fourCases: 0,
  four: 0,
  deeperNodes: 0,
  left: 0
};
for (const row of rows) {
  for (const k of Object.keys(totals)) totals[k] += row[k];
}
if (JSON.stringify(totals) !==
    '{"two":701,"threeCases":301100,"three":5589,"fourCases":1742085,"four":13918,"deeperNodes":140366,"left":0}')
  throw Error('unexpected exact audit totals ' + JSON.stringify(totals));
if (JSON.stringify(high) !==
    JSON.stringify(
        {input: 16192, remaining: 16192, maxThird: 212, maxRelative: 62, maxGap: 61, maxT: 7}))
  throw Error('unexpected high-minimum frontier');
console.log(JSON.stringify({rows, totals, high}));
