// Six copies, minima 7–150. Audit every intermediate frontier.
const search = require('./verify-rows.cjs').dailySearch(6n);
const first = search.twoDeadlines(7, 150);
if (first.summary.base !== 13963 || first.summary.remaining !== 993)
  throw Error('two-deadline audit totals');
const flexible = search.flexibleTwoDeadlines(first.missed);
if (flexible.missed.length !== 968) throw Error('flexible two-deadline total');
const third = search.threeDeadlines(flexible.missed, false);
if (third.counts.cases !== 748409 || third.failed.length !== 538)
  throw Error('three-deadline audit totals');
const fourth = search.fourDeadlines(third.failed);
if (fourth.counts.cases !== 429777 || fourth.failed.length !== 8)
  throw Error('four-deadline audit totals');
const {stats: deeper, leftovers} = search.remainingTails(fourth.failed);
if (leftovers.length || deeper.nodes !== 7180) throw Error('unclosed deeper cases');
console.log(JSON.stringify({
  two: first.summary,
  flexible: flexible.counts,
  third: third.counts,
  fourth: fourth.counts,
  deeper
}));
