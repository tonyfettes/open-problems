# A denominator-free radius at integral slow mass

30 December 2026. Conditional on the same [filling](../quantitative/quantitative_single_fill.md) and [endpoint](single_band_radius_without_qe.md) lemmas as [the polynomial branches](slow_integer_radius.md). This is a bound for a single-band candidate, not a numerical global cutoff. The new step is to separate small-denominator resonances **before** choosing the lattice, including rate one among the possible centers.

Let the full slow prefix have $2\le n\le C$ rates $w_i=1/\beta_i\in[1/100,1)$, with $B=10^6(n+C+1)$. If
$$
 |\sum_i w_i-K|\le B^{-70-60n},\qquad K\in\mathbb Z,
$$
then a sufficient radius is
$$
 r=B^{-300-300n}.
$$
In particular this covers every real integral center. No bound on individual denominators is assumed. For a shorter head require the next deviation below the supplied tail tolerance. This loses a factor exponential in $n\log B$ in the worst case. Use the earlier polynomial branches when available.

## 1. Simultaneous rounding

For each rate take its distance to the nearest rational in $[0,1]$ of denominator at most $n$. Among the $n+1$ disjoint intervals
$$
 [\delta B^{-60},\delta),\qquad \delta=B^{-10-60j},\quad 0\le j\le n,
$$
one contains none of these distances. Use the first such interval. Round distances below $\delta$ to their nearest center and leave the others unchanged. Thus each change is less than $\delta B^{-60}$. Distinct centers are at least $1/n^2$ apart. Every unrounded rate is at distance at least $\delta$ from **every** center. The new total differs from $K$ by less than $\delta B^{-58}$ and each reciprocal changes by less than $\delta B^{-59}$ (the rates remain above $1/101$). Use rounded rates only to design slots. All final tests are at the original ratios.

Remove complete groups of $m$ copies of a reduced $h/m$ as in Section 5 of the polynomial note, including singletons at one. Subtract $h$ from the target for each group. A nonempty remainder has at least two entries since each is between $1/101$ and $1-\delta$ and its mass is still within $\delta B^{-58}$ of an integer. For any rounded rate left, its multiplicity is below its denominator.

If the remainder is empty, retain one group above half and below one as base if available. Otherwise retain one below half if available. If neither exists, the original rates are all within $\delta B^{-60}$ of one or half. The half group has even size. In deviation order it precedes all near-unit labels. Use type 3 on this prefix, or type 2 on the empty prefix if there is no half group. The next deviation is below $2\delta B^{-60}$, smaller than either tolerance in Section 3 of the endpoint note, and the polynomial size guards there give $L<1/r$. No restoration is needed in this endpoint case.

## 2. Base calendar

Write $K'$ for the remaining target, $w$ for the largest remaining design rate, and $M=N-n$ for the ordinary population throughout. Use the shared counts and row arrangements of [Sections 1–3](slow_integer_radius.md) with the following modified parameters. For lattice rates use $p_i=(1+\delta B^{-30})w'_i$ in decreasing order. These are below one. With $k=\lfloor\sum p_i\rfloor$ and $v=1-\{\sum p_i\}$, choose the origin $o$ so
$$
 \delta B^{-25}<v-o<2\delta B^{-25}
$$
avoiding all zero phases. The mass error including inflation is below $\delta B^{-28}$. Therefore each ideal origin below differs from $o$ by less than $3\delta B^{-25}$, and the last phase is $1-(v-o)$. Retain the first three positive appointments per label as before, clipping at three.

**Low base.** If $w\le1/2$, the smallest rate $S$ is at most $1/2-\delta$. Indeed a remaining all-half list could only be a singleton, already excluded. Remove $w,S$ as guards. Their sum lies in $[w+1/101,1-\delta]$, so the lattice is nonempty, $k=K'-1$ and the ideal origin is $w+S$. Take $u=\delta B^{-2}, y=\delta/B$ and use $(1+u,3,3),(2+y,3,3)$. Since $o>p_1+1/200$, $2p_1-o<1$ and $(1+y)p_1<o$, the lattice counts are at most $K'-1,K'$ with the latter reduced by one before $y$. Adding the guards gives the one-donor construction with saving on $(0,u)$.

**Retained complete high group.** Here $1/2+1/(2n)\le w\le1-1/n$. Remove two guards with the dates in Section 3 using $u=\delta B^{-2}$. We have $k=K'-2$ and ideal origin $2w-1$. Both lattice counts are at most $K'-1$: if the first floor reaches one at window start $s<2$, then $s\ge2-10\delta B^{-25}$ and the last floor is nonnegative. Early retirement and the two guards save one on $(u,2u)$.

**Incomplete high base.** Remove one largest rate $w>1/2$. Here $k=K'-1$ and the ideal origin is $w$. Define a top block including the removed rate by extending across consecutive gaps at most $g$. Set
$$
 (g,u)=
 \begin{cases}
 (B^{-4},\delta B^{-2}) & w>1-1/(4n),\\
 (\delta B^{-4},B^{-3}) & w\le1-1/(4n).
 \end{cases}
$$
Translate the remaining block right by $\tau=\delta B^{-10}$. Both choices give $ug>\tau$. The removed guard uses $(1+u,2+u,3)$. Crucially, a small guard delay and a small separation gap are never required simultaneously.

Every translated phase is farther than $\delta/2$ from the endpoints. In the near-unit case all block deficits are between $\delta$ and $1/(4n)+nB^{-4}$. The phase after the first $j$ block entries, counting the removed one, equals minus the sum of their deficits modulo one up to error $4\delta B^{-25}$. The sum lies between $j\delta$ and $1/3$. In the other case the phase differs from $jw$ modulo one by at most $n^2g+4\delta B^{-25}<\delta/2$. For unrounded $w$, the distance of $jw$ to the integers is at least $j\delta$ for $2\le j\le n$. For rounded $w=h/m$ the whole block equals $w$ by center separation and the empty interval. Thus $j<m$ and the distance is at least $1/m$. In particular the last lattice phase cannot be translated.

For clarity, in the floor sum of Section 2 the internal translated differences are nonpositive even at $s<\tau$, where both floors are $-1$. The boundary difference is nonpositive for $s\ge u$ by $ug>\tau$, vanishes before $\tau/4$ by phase separation, and is at most one elsewhere. The initial floor stays negative through $1+\tau/4$: either the delay pays for the origin error since $p_1>1/101$, or the first gap exceeds $g$. It stays at most zero through 2 since $w\le1-\delta$. The last floor is at least $-1$. Hence the lattice first count is at most $K'$ before $u$ and $K'-1$ afterwards, also $K'-1$ before $\tau/4$. The second is at most $K'$ and at most $K'-1$ before $\tau/4$. The one-donor calendar saves one on $(0,\tau/4)$.

In all three cases the untranslated first-row lattice count is $k$ by telescoping at zero, and translation cannot raise it. With the stated donors the last ordinary first is by $M+K'$ and both free gaps are bounded by $M+K'$ before restoration. The one-donor last wait is at most $M+K'-1$. Base strict head waits have slack above $\delta B^{-31}$ with room to spare: inflation saves at least $\delta B^{-30}/2$ on full periods, translated initial phases have the separate endpoint margin, and the guard choices save at least $u$ or a larger margin.

## 3. Restoration and lifting

Write $l$ for the saving interval's left endpoint. For successive removed groups put $b_i=l+i\delta B^{-14}$ and $e=\delta B^{-18}$. Use the residue shifts of Section 5 for $m>1$. For $m=1$ use
$$
 (b_i,1+b_i-e,2+b_i-2e).
$$
The unit group has one first-row slot and adds at most one per window except for a possible extra on $(b_i-e,b_i)$ in the first and $(b_i-2e,b_i-e)$ in the second. All group extras lie in disjoint neighborhoods $[b_i-(n+2)e,b_i]$ in the first quarter of the saving interval. For nonunit groups $b_i<1/(2h)$, so strict original grid waits retain at least $b_i-2he$ slack and the tight edges gain at least $e$. The unit slots also have at least $e$ slack. Each group adds exactly $h$ first-row slots and increases the permissible guard by $h$. The middle half of the saving interval remains available.

Pack all distinct interior cuts including the marked boundaries by Section 4 with spacing $\delta B^{-36}$. Fewer than $B$ cuts move by at most $\delta B^{-35}$ each. After undoing the rate rounding the head margins still exceed $\delta B^{-31}$. The marked width exceeds $\delta B^{-12}$. Use charges $K-n-1,K-n$ and guard $K-n$ relative to $N$. The mean margin exceeds $\delta B^{-13}$ by the original mass hypothesis, and the suffix margin exceeds $1/2$.

Put $H=B^{40}/\delta$, $\eta=\lambda=1/H$, head half-width $H^{-2}$, $Z=H^{-4}$ and $L=H^5$. Take $J=20(n+2)$ and cap $C+2J+10$, both below $B$. The filling constant is below $B^7H^3$. Thus $F(J+1)(Z+(C+2)/L)<1$ and $F(J+1)^3<L$. Expansion by $C/L$ costs less than another head half-width and reciprocal budget loss is at most $2nH^{-2}/(1/50)^2$. The margins survive, with room for rational cut approximation. Finally $H\le B^{50+60n}$, so $Z>r$ and $L<1/r$. For the first empty interval at index $j$, the sharper radius $B^{-300-300j}$ works under the corresponding mass error $B^{-70-60j}$.

## Checks and limitations

Run `python3 -B 3-Visits/scripts/large_minimum/check_slow_scales.py`. The 1,022 profiles include balanced perturbations on several scales. The checker matches rounded labels back to their original rates, tests packed waits and replays compressed integer dates at $L$ for strict words. Endpoint calls check the input regime only. These finite tests do not verify the general allocation lemma. The scale count still grows with the number of occupied distance intervals. A uniform polynomial radius in $C$ and the behavior outside the stated integer neighborhoods remain separate questions.
