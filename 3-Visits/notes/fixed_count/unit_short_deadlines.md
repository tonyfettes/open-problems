# Density-one 3-Visits when each short deadline is N−1

## Theorem

For N≥2 tasks at reciprocal density at most one, if every deadline is at least N−1, the instance admits a 3-Visits calendar. Equivalently, only the tasks below the task count need a restriction: each of them has deadline N−1. The long deadlines can all differ and can be arbitrarily large. This strengthens the case with deadlines N−1, N and N+1.

Let r be the number of short tasks, b the number of long tasks of deadlines N+c_j with c_j>0, and T=r+b. Ordinary tasks have deadline N. With no short tasks, use identical rows. Otherwise the density condition gives

    r/(N−1) ≤ Σ_j c_j/(N+c_j).

In particular b≥1 and r<Σ_j c_j. We use three rows of N days, reserving the first T columns for exceptional labels and the other columns for ordinary tasks.

## Capacity for the first and last columns

When T=N, the density inequality is also equivalent to Σ_j 1/(N+c_j)≤(b−1)/(N−1), so b≥2. Write c̄ for the average excess. Convexity gives b/(N+c̄)≤(b−1)/(N−1) and hence r≤(b−1)c̄. The sum of the largest b−1 excesses is at least (b−1)c̄. If the excesses differ this last comparison is strict. Thus, unless all excesses are one common c and r=c(b−1), we have r≤Σ_j c_j−min_j c_j−1.

In the excluded equality case, use repeating groups of c short slots followed by one long slot, cycling through each type separately. The short waits are (c+1)(b−1)=N−1 and the long waits are (c+1)b=N+c. Every first date meets its deadline. Keep only three visits per task and compact unused days.

If all long excesses are 1, then b≥r+1. Outside the equality case, 2r+1≤N−1. This case follows from the independent [construction for long deadlines equal to N+1](unit_long_deadlines.md).

## Construction

Let Z be a longest task, with excess c_*. Order the other long labels B₁,…,B_(b−1) by nonincreasing excess c₁≥⋯≥c_(b−1). Choose
- x₀ between 1 and c_*−1;
- xᵢ between 0 and cᵢ for 1≤i≤b−1;
- Σᵢxᵢ=r, with x_(b−1)=0 if T=N.

These integral choices exist by the capacity inequalities above. If b=1, T<N, choose x₀=r and use the separate three rows below.

In row one, put x₀ distinct shorts in the first run, repeating the first short in columns 1 and 2. Put B₁ next, then a run of x₁ shorts, then B₂, and so on through B_(b−1) and a final run of x_(b−1) shorts. The repeated short takes the place of Z. If the long positions are l₁<⋯<l_(b−1), we have l₁=x₀+2≥3.

In row two, place the first short in column 1 for its final visit. Shift every other short left one column in row two and left one more in row three. Fill the resulting openings in order:

- Row two columns l₁−1,…,l_(b−1)−1,T with Z,B₁,…,B_(b−1).
- Row three columns l₁−2,…,l_(b−1)−2,T−1,T with Z,Z,B₁,…,B_(b−1).

The first short visits on days 1, 2 and N+1. The other shorts have return waits precisely N−1. Every first short visit is by N−1 because either T≤N−1 or the last column begins with a long label. Z first visits on day N+x₀+1≤N+c_*, then visits N−1 days later and once more in that same row. Between the first and second rows Bᵢ advances xᵢ columns. Between the second and third it advances x_(i+1) columns, with x_b=0. Both advances are at most cᵢ since c_(i+1)≤cᵢ. Its two return waits are consequently within its deadline. The order of the long excesses lets each label pay for two successive advances.

For b=1, use the successive block rows below. Then Z first visits on day N+r+1≤N+c_*. The shorter tasks satisfy the same displacement bounds as above.

    A₁ A₁ A₂ … Aᵣ
    A₁ A₂ … Aᵣ Z
    A₂ … Aᵣ Z Z

Each row has T columns in the block. Fill outside the block with the ordinary labels in identical columns each row. Every task occurs exactly three times.

## Exact example and replay

At N=15, take seven deadlines 14, five deadlines 15 and three deadlines 18. Their density is exactly one. Label the groups A–G, K–O and H–J. The same construction gives

    A A B H C D E I F G K L M N O
    A B J C D E H F G I K L M N O
    B J C D E J F G H I K L M N O

A stand-alone verifier replayed 517,408 eligible profiles across the exhaustive range N≤18, b≤8 and c_j≤7 plus 20,000 seeded samples with N≤500. The eligible set included 435,741 profiles with positive short count and unequal long deadlines, including 73,182 such profiles with no ordinary labels. Integer arithmetic checked density and a separate pass checked every first date and return gap. Earlier specialized replays also passed 804,067 homogeneous-long profiles and 493,903 two-long profiles. The theorem covers every instance with min deadline at least N−1. Instances with deadlines below N−1 remain outside its scope.

[One-long and several-long examples in Tony’s public notes](https://github.com/tonyfettes/open-problems/blob/a5d54532786d54af72559de3204faa37822411ac/3-Visits/notes/one_fast_one_slow.md#several-long-deadlines) · [Executable replay](../../scripts/fixed_count/check_unit_short_deadlines.mjs)
