# Polynomial neighborhoods at integral slow mass

Conditional research result, 30 December 2026. This continues [the fast-prefix reduction](https://github.com/tonyfettes/open-problems/commit/1707190c491128958a48fa05517bf0458c5dd1b6). It uses the three-row filling and twice-period tests in [the single-band radius note](https://github.com/tonyfettes/open-problems/blob/1707190/3-Visits/notes/large_minimum/single_band_radius_without_qe.md). The translated lattice is adapted from [finite_integral_slow.md](https://github.com/tonyfettes/open-problems/blob/1707190/3-Visits/notes/single_band/finite_integral_slow.md). No height estimate or exhaustive enumeration of physical sizes is used.

## Scope

Let the entire head consist of $n\le C$ slow ratios in $(1,100]$. Sort their rates $1/\beta_i$ as $1>w_1\ge\cdots\ge w_n\ge1/100$. Permute labels back after constructing the word. Put $B=10^6(n+C+1)$, $d=B^{-20}$ and assume $|\sum w_i-K|\le B^{-70}$ for an integer $K$. For a full head (or a shorter prefix with the next deviation below the stated tolerance $Z$), the single-band radius $B^{-240}$ suffices in the following overlapping regimes, subject to the cited filling hypotheses. The empty and singleton cases already have type 2.

1. $w_1\le1/2+B^{-23}$. This includes **all** deadlines at least twice the ordinary scale.
2. $w_1\le1-d$ and the top block passes the nonresonance test in Section 2. In particular a gap $w_1-w_2>B^{-28}$ suffices under this cap.
3. $w_1\le1-d$, $w_1+w_2\ge1+d$, and either $w_1-w_3\ge d$ or $w_n\ge1/2+d$. Here $n\ge3$ follows from the mass condition.

In particular, apart from the near-unit strip $w_1>1-d$, any failure not covered by Section 1 must have a top rate within $B^{-24}/j$ of an integer multiple of $1/j$ for some $2\le j\le n$, and at least $j$ rates within $B^{-27}$ of the top. These are restrictions on a residual case, not an infeasible instance.

## Shared counts

Write $M=N-n$ for the ordinary population. Charges are relative to $M$, so the budget is $\sum w_i$. Subtract $n$ from both charges and guard when converting to the filling lemma at $N$. The target is to keep both return gaps at most $M+K$, with a saving of one on a common interval of polynomial length, and guard threshold $M+K$.

For a residual lattice list with rates $w'_1\ge\cdots\ge w'_l$, take $p_i=(1+B^{-65})w'_i$. All applications below have $p_i<1$. Let $\sigma=\sum p_i$, $k=\lfloor\sigma\rfloor$ and $v=1-(\sigma-k)$. Choose $o\in(v-2B^{-62},v-B^{-62})$ avoiding the finitely many zero phases. Set $a_0=o$, $a_i=\{a_{i-1}+p_i\}$. In all uses $o>0$, $a_l=1-v+o$ and the carry count is $k$. Give each task its first three positive lattice dates $(a_i+j)/p_i$ for $j=0,1,2$, applying any stated translation before clipping at 3. Clipped dates go after all ordinary ranks. The first-row count is at most $k$ by telescoping at zero before translation, since translations are nonnegative.

For an untranslated list the number of appointments in a unit window starting at $s\ge0$ is bounded by

$$k+\lfloor sp_1-o\rfloor-\lfloor sp_l-a_l\rfloor.$$

Indeed, use the full two-sided lattices for an upper bound, then telescope. The internal floor differences are nonpositive by rate order. We only need open phases between cuts. Let $M_1(t),M_2(t)$ count these appointments for $s=t,1+t$, $0<t<1$.

Sections 1 and 2 use one ordinary label at days 1,2 and immediately after the first row, followed by the other $M-1$ ranks in row two. Row three has only those ranks before insertions. The base gaps are $M,M-1$. At most $K-1$ first-row insertions give last ordinary first by $M+K$ and third appointment of the reserved label by $M+K+1$, which suffices for its last gap. Put any slow dates exactly at the first boundary after this ordinary appointment.

## 1. Around and below rate one half

If $w_n\ge1/2-d$, then $|K-n/2|\le nd+B^{-70}<1/2$, hence $n$ is even. The ratios are within $5d$ of two. This fits the type-3 test since $5d<1/[4\cdot10^{11}(C+2n+15)^2]$.

Otherwise remove a largest and a smallest rate $T,S$ with sum $b$. Then $b<1-d/2$ and $b\ge w_1+1/100$. The residual list cannot be empty by the integer-distance hypothesis. Its lattice has $k=K-1$ and $|v-b|<B^{-63}$. Thus $o>p_1+1/200$ and $2p_1-o<1$. The lattice contributes $M_1\le K-1$ and $M_2\le K$, with $M_2\le K-1$ for $t<B^{-21}$.

Set $u=B^{-22}$, $y=B^{-21}$ and give $T$ dates $(1+u,3,3)$ and $S$ dates $(2+y,3,3)$. These waits fit strictly because $1/w_1\ge2-4B^{-23}$ and $1/w_n>2+4d$. The extra counts are $E_u$ and $1-E_u+E_y$, where $E_x=1$ after $x$ and zero before it. The desired two bounds follow, with a common saving for $0<t<u$. This extends the mixed endpoint construction to unequal rates on both sides of one half.

## 2. A translated block of unequal rates

Set aside $w_1=w$ and take the longest initial block of size $b$ in the original list whose consecutive gaps are at most $B^{-28}$. Require

$$\operatorname{dist}(jw,\mathbb Z)>B^{-24}\qquad(2\le j\le b).$$

For $b=1$ there are no such tests. The remaining lattice has $k=K-1$ and $|v-w|<B^{-63}$. Translate the first $b-1$ lattice tasks right by $\tau=B^{-52}$, leaving all others fixed. For each translated index $i$ the phase $a_i$ differs modulo one from $(i+1)w$ by less than $B^{-25}$ because the top block has diameter at most $nB^{-28}$ and there are at most $n$ additions. Thus every translated phase is at distance greater than $B^{-24}/2$ from either endpoint. This makes its translated first wait strict. All subsequent gaps fit by the rate multiplier.

Put $u=B^{-22}$. The removed task gets dates $(1+u,2+u,3)$, with slack since $w\le1-d$. Write $s_i=s-\tau$ on translated indices and $s_i=s$ elsewhere. In the telescoping bound replace $s$ at the two ends by $s_1,s_l$ and add the internal terms

$$\lfloor s_{i+1}p_{i+1}-a_i\rfloor-\lfloor s_i p_i-a_i\rfloor.$$

Within a translated block these terms are nonpositive for $s\ge\tau$ by monotonicity. For $s<\tau$ both floors equal $-1$ by the phase separation just proved. This small-window check is needed when the rates are unequal. The sole possible boundary term is nonpositive for $s\ge u$ since $u B^{-28}>\tau$. It is at most one for $s<u$, and zero for $0\le s<\tau/4$ by the same separation. The last floor is at least $-1$ except possibly if all are translated and $s<\tau$. In that case $a_l$ would have to be within $2B^{-62}$ of one, contradicting its separation. Equivalently the nonresonance test excludes a full translated remainder.

The initial floor is negative up to $s=1+\tau/4$ and at most zero through $s=2$. Indeed with translation $p_1\le w+B^{-65}$ and $o>w-3B^{-62}$, so the translation pays for the discrepancy. Without translation $w-w_2>B^{-28}$ pays for it. Therefore $M_1\le K$ before $u$ and $M_1\le K-1$ afterwards, with the latter bound also before $\tau/4$. Also $M_2\le K$ with $M_2\le K-1$ before $\tau/4$. The removed task adds $E_u,1$ respectively. With the two different base gaps this saves one on $(0,\tau/4)$.

## 3. Two guards without translating tied top rates

Remove $w_1,w_2$. The lattice has $k=K-2$ and $|v-(w_1+w_2-1)|<B^{-63}$. Its first count satisfies $M_1\le K-1$. For the second count the same bound holds if $2p_1-o<1$, in particular if $w_1-w_3\ge d$ because $2w_3\le w_1+w_2-d$.

If instead $w_n\ge1/2+d$, the bound still holds. For $s=1+t<2$ the top floor is at most one. When it equals one, $s\ge(1+o)/p_1\ge 2-10B^{-62}$ since $w_1+w_2\ge2w_3$ and $w_3>1/2$. There $sp_l>1>a_l$, so the last floor is nonnegative. This proves $M_2\le K-1$ even in the tied case.

Complete one ordinary label on days 1–3 and use three rows of the other $M-1$ ranks. Both base gaps are $M-1$. Let $u=B^{-22}$. Give the removed labels dates $(1+u,2+2u,3)$ and $(1+3u,2+4u,3)$. Both fit with strict slack. Their combined counts are at most two in each window and at most one in both for $u<t<2u$. Thus both gaps are at most $M+K$, saving one on that interval. The last ordinary first is by $M+2+k=M+K$.

## 4. Lifting and radius

Choose a closed middle half of each saving interval and include both boundaries as cuts. Include all event and indicator phases, keeping coincident events together and exact row boundaries fixed. Move the ordered distinct interior cuts $x_i$ to $(1-(l+1)B^{-70})x_i+iB^{-70}$, where $l$ now counts cuts. There are fewer than $B$ cuts. Each moves by less than $B^{-69}$, so the interval remains longer than $B^{-54}$ and every strict slow wait keeps slack greater than $B^{-66}$ by the multiplier and the displayed guard choices. Slot counts survive because order does. Use adjacent charges $K-1,K$ relative to $M$ on the marked region and its complement. The mean and suffix margins exceed $B^{-55}$, including the mass error. The ordinary donor in Sections 1–2 uses an exact integer count for its final wait. In Section 3 the retirement needs only days 1–3.

In the strict word use $J$ large enough for all the linear counts and $K_{cap}\ge\max(C,n+K+2)$, both at most $B$. Take $\lambda=\eta=B^{-72}$, head box radius $B^{-77}$, $Z=B^{-230}$ and $L=B^{235}$. Then $F=10^9(K_{cap}+1)^4/(\eta^2\lambda)<B^{223}$. The two size inequalities and width bound in test (5) hold. Expanded head perturbations cost at most $2B^{-77}$ per wait and $2nB^{-77}/c^2$ in budget, with $c=1/50$. The chosen margins survive. Rounding all free cuts rationally with their order fixed is possible. In the type-3 case use its original interval width and size bounds directly. In every case $Z>B^{-240}$ and $L<B^{240}$.

This is a partial result. The full positive-deviation cap alone does not separate the largest rate from one. A near-rational top block in a mixed spectrum with at least three almost tied top rates can still evade all three strict constructions.

## 5. All rational integer-mass centers with a bound on individual denominators

There is a further bound independent of the common denominator. Suppose the rates are rational of reduced denominators at most $D$ and their sum is exactly integral. In this section increase $B$ to $10^6(n+C+D+1)$. Then the radius $B^{-240}$ suffices, even for the residual mixed spectra above. This also covers neighborhoods of these centers by using half the stated head intervals and smaller perturbations. For the twice-period branch keep its common interval. The proof uses the primitive-group idea of the reference with explicit scales.

If all rates are at most $1/2$, Section 1 applies. Otherwise remove as many complete primitive groups as possible at **every** rate $h/m$ in lowest terms (each group consists of $m$ tasks of total rate $h$). Let $K'$ be the integer mass of the remainder.

* For a nonempty remainder, there are at least two tasks. Use Section 2 there, with the enlarged B throughout. The largest rate is at most $1-1/D$, distinct rates differ by at least $1/D^2$ and the top multiplicity is below its reduced denominator. Every distance in the top test is at least $1/D$. The common saving includes $(0,B^{-52}/4)$.
* For an empty remainder, keep one complete group of rate above one half as the base instead. Its size is at least three and Section 3 applies by the last-rate condition. Now $K'$ denotes its mass and the common saving includes $(B^{-22},2B^{-22})$.

The base uses the same $M$ ordinary tasks as the final word. More precisely, treat removed tasks as absent when computing the base slot counts. All bounds relative to $M$ are unchanged. We next restore each removed group with its first-row count $h$ and its two window contributions at most $h$, except that the second may be $h+1$ on one short interval inside the common saving. Keep a separate subinterval for a final charge saving.

Number the restored groups by $i=1,2,\ldots$. Let $l$ be the left end of the base saving interval of length $W$. Put $b_i=l+iB^{-55}$ and $e=B^{-59}$. These phases are in the first quarter of the interval. In each of three rows use the $h$ slots at $b_i+j/h$ for $0\le j<h$. Cycle the $m$ labels in order over the $3h$ slots and append all missing visits at the tail. No label occurs more than three times in the slots. The unperturbed waits and returns are at most $m/h$. Every initial wait or clipped gap that is strict has slack at least $B^{-55}$: dates are a multiple of $1/h$ plus $b_i$, and $B^{-55}\le b_i<1/(2h)$. A label first appearing at the tail requires $m>3h$ and also has strict slack.

* If $h<m<2h$, set $a=m-h$. Write the residues in order $0,a,2a,\ldots,(h-1)a$ modulo $h$. Move the residue at zero-based path position $j$ by $-je$ in every row. In row three move residue zero by $-he$ instead of zero. Edges to a successor residue now shorten by $e$. The sole wrap to residue zero can only go from row one to three and is shortened too. The altered slot is never a source of an in-row-calendar return.
* If $m=2h$, primitivity forces $h=1$. Move the last slot by $-e$.
* If $2h<m<3h$, move residue $j$ by $-je$ in every row. The only return edges inside the calendar increase the index by $m-2h$, so they shorten by at least $e$.
* If $m\ge3h$, no return lies within the rows. Use the original slots.

All orders survive and the original strict margins lose at most $2he$. The first two rows agree. Only in the first two cases does the third differ, by one earlier slot, giving the claimed possible extra window on $(b_i-he,b_i)$ with endpoints interpreted by cut order. These intervals are disjoint and lie in the saving interval because $he<B^{-58}$. Keep the middle half of the base saving, free of all extras. Thus the final charges are bounded by $K$ everywhere and $K-1$ there. Each group adds $h$ to the first-row bound as required. In the one-donor case all added first visits precede its third visit, increasing that wait by just the added mass. The final normalization subtracts the full $n$ only once.

Apply the same packing and lifting from Section 4. The restored margins exceed $B^{-66}$ before packing and the number of added slots and cuts is linear in $n$. The result depends on the largest individual denominator. Approximating arbitrary rates with denominators at most $D$ does not automatically land inside the much narrower $B^{-77}$ head boxes. This leaves a genuine gap for unrestricted real profiles.

## Regression scope

Run `python3 -B 3-Visits/scripts/large_minimum/check_slow_integer.py` from the repository root. The checks enumerate multisets of two through six rates on denominator grids 5, 8 and 11, selecting integral sums. All 984 grid cases pass at least one branch, including three requiring the primitive fallback in this implementation. The script also exercises nonintegral perturbations and joint restoration of primitive groups. It checks normalized waits and both window counts on all open runs after packing for the strict branches. It also reconstructs compressed integer rows at $N=B^{235}$, checking the head dates, donor and same-rank returns directly. It does not replay the final integer filling algorithm or independently prove the twice-period endpoint theorem.