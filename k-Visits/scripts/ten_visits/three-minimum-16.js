const verifyRows = require('./verify-rows.cjs');
const rows = [16];
const total = verifyRows(rows, 3n, {finiteHeads: true});
console.log(JSON.stringify(total));

const expected = {
  rows: 1,
  two: 50,
  three: 3240,
  afterThree: 550,
  four: 17771,
  afterFour: 2554,
  deep: 89997,
  left: 0
};
for (const [key, value] of Object.entries(expected))
  if (total[key] !== value) throw Error('unexpected ' + key + ': ' + total[key]);
