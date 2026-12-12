# Two long deadlines when every other deadline is below the task count

Let N=P+1 be the task count. Suppose two designated tasks have deadlines M_X≤M_Y, both larger than P, and every other deadline is at most P. Reciprocal density at most one implies 3-Visits feasibility. The deadlines below P can all differ. The proof extends the dense case with one deadline below N−1. For N≥2, a density-at-most-one instance must have at least two deadlines at least N: otherwise N−1 short deadlines already contribute at least one before accounting for the final task. The theorem excludes exactly two such deadlines as well. Every density-at-most-one counterexample must therefore have at least three deadlines at least N. When every other deadline equals P, use the [unit-deficit theorem](unit_short_deadlines.md).

Write the r≥1 deadlines strictly below P as P−h₁,…,P−h_r with h₁≥⋯≥h_r≥1. Put U=Σ_i h_i/(P−h_i) and H=Σ_i h_i. Density gives

    1/M_X + 1/M_Y ≤ (1−U)/P.

Hence U<1 and h₁<P/2. Set p₀=1 and pᵢ=1+Σ_{j≤i}h_j for i≥1. The first i denominators P−h_j are at most P−h_i, so (pᵢ−1)/(P−hᵢ)≤U<1. In particular pᵢ≤P−hᵢ, so these columns all fit. We have PU>H, which gives

    M_X ≥ P/(1−U) > P+H,
    M_Y ≥ 2P/(1−U) > 2P+2H.

Use three P-day frames with the following labels at the columns p₀,…,p_r. Keep the P−1−r tasks of deadline P in the other columns, in the same positions every frame.

    A₁ A₁ A₂ … A_r
    A₁ A₂ … A_r X
    A₂ … A_r Y X

Append X,Y,Y. Task A₁ uses days 1,1+h₁,P+1 with waits h₁ and P−h₁. Task Aᵢ for i≥2 first visits at pᵢ≤P−hᵢ and then waits P−hᵢ and P−h_(i−1). The ordering of the h_i makes both waits fit. X first visits at P+p_r≤M_X, then waits P and P+1−p_r. Y first visits at 2P+p_(r−1)≤M_Y since p_(r−1)≤1+H≤2H. Its next two gaps are P+2−p_(r−1) and 1. The former is at most P+1, already within M_Y. The calendar has 3P+3=3N days.

The proof uses the ordered short columns in the [one-long construction](https://github.com/tonyfettes/open-problems/blob/a5d54532786d54af72559de3204faa37822411ac/3-Visits/notes/one_fast_one_slow.md#arbitrarily-many-short-tasks-and-a-single-long-deadline). Using frames one day shorter than the full task count makes room for a second long label and the final three visits.

The exact-density instance with three deadlines 8, five deadlines 9, and long deadlines 24 and 36 has the calendar below. Labels A–C are the three shortest, D–H have deadline 9, and I and J are the long labels.

    AABCDEFGH
    ABCIDEFGH
    BCJIDEFGH
    IJJ

The verifier passed 121,670 eligible instances with at least one deadline below P, including 197 at exact density one and cases with up to 450 deadlines below P. It exhaustively checks the stated program grid and then seeded inputs through P=500. Visit verification is separate from the exact reciprocal test.

[Executable verifier](../../scripts/fixed_count/check_two_long_deadlines.mjs) · [Theorem for at most one deadline below N−1](second_minimum.md#second-construction)
