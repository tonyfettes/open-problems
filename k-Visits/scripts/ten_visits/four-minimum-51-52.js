const verifyRows = require('./verify-rows.cjs');
const rows = [51, 52];
const total = verifyRows(rows, 4n);
const expected = {
  rows: 2,
  two: 292,
  initial: total.initial,
  three: 29974,
  afterThree: 2310,
  four: 148106,
  afterFour: 8071,
  deep: 187311,
  left: 0
};
if (JSON.stringify(total) !== JSON.stringify(expected)) throw Error('unexpected exact totals');
console.log(JSON.stringify(total));
