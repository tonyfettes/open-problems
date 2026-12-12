const verifyRows = require('./verify-rows.cjs');
const rows = Array.from({length: 40}, (_, i) => i + 5);
const total = verifyRows(rows, 4n);
if (JSON.stringify(total) !== JSON.stringify({
      rows: 40,
      two: 1962,
      initial: 1914,
      three: 66130,
      afterThree: 7041,
      four: 168777,
      afterFour: 12598,
      deep: 117500,
      left: 0
    }))
  throw Error('unexpected totals');
console.log(JSON.stringify(total));
