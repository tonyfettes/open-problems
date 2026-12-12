const verifyRows = require('./verify-rows.cjs');
const rows = [45, 46, 47, 48, 49, 50];
const total = verifyRows(rows, 4n);
console.log(JSON.stringify(total));
