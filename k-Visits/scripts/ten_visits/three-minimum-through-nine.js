const verifyRows = require('./verify-rows.cjs');
const rows = [4, 5, 6, 7, 8, 9];
const total = verifyRows(rows, 3n);
console.log(JSON.stringify(total));
