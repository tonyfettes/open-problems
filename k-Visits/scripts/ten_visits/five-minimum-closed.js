const verifyRows = require('./verify-rows.cjs');
const rows = Array.from({length: 84}, (_, i) => i + 67);
const total = verifyRows(rows, 5n);
if (JSON.stringify(total) !== JSON.stringify({
      rows: 84,
      two: 15788,
      initial: 3323,
      three: 413093,
      afterThree: 16463,
      four: 67590,
      afterFour: 2014,
      deep: 5131,
      left: 0
    }))
  throw Error('unexpected totals');
console.log(JSON.stringify(total));
