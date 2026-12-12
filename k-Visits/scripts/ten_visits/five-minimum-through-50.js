// Five copies, minima 6–50. Count individual dates and tail multiplicities.
const {twoDeadlines, flexibleTwoDeadlines, threeDeadlines, fourDeadlines, remainingTails} =
    require('./verify-rows.cjs').dailySearch(5n);
const base = twoDeadlines(6, 50), f = flexibleTwoDeadlines(base.missed);
const total = {
  two: 0,
  threeCases: 0,
  three: 0,
  fourCases: 0,
  four: 0,
  deeperNodes: 0,
  left: 0
};
for (let a = 6; a <= 50; a++) {
  const input = f.missed.filter(x => x[0] === a), g = threeDeadlines(input, true),
        h = fourDeadlines(g.failed), l = remainingTails(h.failed);
  total.two += input.length;
  total.threeCases += g.counts.cases;
  total.three += g.failed.length;
  total.fourCases += h.counts.cases;
  total.four += h.failed.length;
  total.deeperNodes += l.stats.nodes;
  total.left += l.leftovers.length;
}
if (JSON.stringify(total) !== JSON.stringify({
      'two': 672,
      'threeCases': 135686,
      'three': 2336,
      'fourCases': 420084,
      'four': 3017,
      'deeperNodes': 1038865,
      'left': 0
    }))
  throw Error('unexpected frontier');
console.log(JSON.stringify(total));
