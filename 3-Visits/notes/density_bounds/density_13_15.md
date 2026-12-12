# A universal density guarantee of 13/15 for 3-Visits

**Theorem.** Every 3-Visits instance with positive integer deadlines
$d_1,\ldots,d_n$ and density $\rho=\sum_i 1/d_i\le13/15$ has a feasible schedule.

**Proof.** The empty instance is trivial. If the minimum deadline is at most 4,
the [small-minimum results](../small_minima/small_minima.md) cover density up to 1: the opening
theorem handles minima at most 3, and the final section handles minimum 4.

Otherwise every deadline is at least 5. Apply [Arisan's Theorem 1.3](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/387.pdf#page=2)
to obtain a perpetual integer pinwheel schedule at density at most $13/15$.
The theorem does not restrict the number of distinct deadlines. Read the
schedule from day 1 (for a two-sided schedule, restrict to the positive
days). Its first $d_i$ days contain a visit to task $i$, and successive visits
to that task are at most $d_i$ days apart. Keep only the first three visits to
each task and delete every other day. This leaves exactly $3n$ occupied days.
Compaction cannot increase a first-visit date or the gap between retained
visits, so the resulting word is a feasible 3-Visits schedule. $\square$

The proof uses Arisan's computer-assisted perpetual theorem as an external
result; its [Lean certificate archive](https://doi.org/10.5281/zenodo.23406104)
is not reproduced here. For comparison, [Guo, Theorem 6.3](https://doi.org/10.5281/zenodo.24621183)
gives $17/20$ directly for the same finite model. The
[three-date span argument](three_date_span.md) gives $4251/5000$ and
independent structural bounds on minimum-task counterexamples.
The $13/15$ guarantee is inclusive; it does not establish a matching finite
obstruction or settle the density-one question.
