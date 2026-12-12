const verifyRows = require('./verify-rows.cjs');
const rows = [17];
const total = verifyRows(rows, 3n, {finiteHeads: true, stagedPairs: true});
console.log(JSON.stringify(total));


const expected = {
  rows: 1,
  two: 62,
  three: 4247,
  afterThree: 789,
  four: 21276,
  afterFour: 3842,
  deep: 72589,
  left: 0
};
for (const [k, v] of Object.entries(expected))
  if (total[k] !== v) throw Error('unexpected ' + k + ': ' + total[k]);
