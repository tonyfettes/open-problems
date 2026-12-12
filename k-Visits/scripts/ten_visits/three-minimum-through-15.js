const verifyRows = require('./verify-rows.cjs');
const rows = [10, 11, 12, 13, 14, 15];
const total = verifyRows(rows, 3n, {finiteHeads: true});
console.log(JSON.stringify(total));

const expected = {
  rows: 6,
  two: 169,
  three: 4962,
  afterThree: 1025,
  four: 18230,
  afterFour: 3097,
  deep: 36446,
  left: 0
};
for (const [key, value] of Object.entries(expected))
  if (total[key] !== value) throw Error('unexpected ' + key + ': ' + total[key]);
