# Four vacant columns and an arbitrary number of other tasks

Fix $D\ge5$ and designate $m=D-4$ tasks with deadline $D$. Write the $k$ other deadlines as $e_1\le\cdots\le e_k$. The density hypothesis is $\sum_i D/e_i\le4$. The designated tasks stay in the instance throughout the reductions. The other deadlines may be smaller than, equal to, or larger than $D$.

**Theorem.** At density at most one, any instance with at least $D-4$ tasks of deadline $D\ge5$ has a three-visit schedule. Only $D-4$ of them need to be designated. The number, deadlines and multiplicities of all remaining tasks are arbitrary.

## Reducing a counterexample at fixed width

If this family contains a counterexample at a fixed $D$, choose one with as few exceptional tasks as possible. It has $k\ge7$ by the [six-exception theorem](six_exceptional_tasks.md). That theorem uses the results through deficiency three. It holds independently of the argument below. A deadline at most five is covered by the [small-minimum theorems](../small_minima/minimum_five.md), settling $D=5$ in particular. If any exceptional deadline equals $D$, the [three-vacant-column theorem](deficiency_three_finite.md) applies.

Put $n=m+k$. Delete the last exception if $e_k\ge3n-2$, compact the smaller schedule and append its three visits. Thus $e_k\le3n-3$. Density gives $kD\le4e_k$, and hence
$$
 (k-12)(D-12)\le84.
$$
In particular $k\le12$ if $D\ge97$. At $13\le D\le96$ the upper bound is $12+\lfloor84/(D-12)\rfloor$.

There is a useful ceiling on each coordinate. For $0\le i<k$, schedule the designated tasks and the first $i$ exceptions by minimality. Append three rounds of the $k-i$ remaining tasks in increasing deadline order. The last first visit is on day $3(m+i)+k-i=n+2(m+i)$ and each return gap is $k-i$. Consequently
$$
 e_{i+1}\le n+2(m+i)-1
$$
in the least counterexample. More precisely the same split works whenever $e_{i+1}\ge k-i$ and $e_{i+j}\ge3(m+i)+j$ for every $1\le j\le k-i$.

These coordinate ceilings also give $(k-12)(D-8)<40$ for $k>1$ by the [general suffix count](deficiency_reduction.md#bounds-valid-for-all-positive-deficiencies). Thus $k\ge13$ actually requires $D\le47$. Using the initial, wider finite range through 96 gives the same conclusion and permits a separate check across the overlap.

## Bounding the count at widths six through twelve

For a prefix of $m+i$ scheduled tasks let $s=3(m+i)-1$, and let $R$ bound the residual density of the unread suffix. If its minimum is $v>s$, the deadlines tightened by $s$ have density at most $Rv/(v-s)$. At or below $C=5/6$ they have a perpetual schedule. The [early-start lemma](../small_minima/small_minima.md#starting-all-tasks-one-day-earlier-in-a-periodic-schedule) chooses a cut in that schedule so every task starts at least one day before its tightened deadline. Keeping its first three visits and appending after the prefix then meets every original deadline. This step uses [Kawamura's perpetual scheduling theorem](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf).

Start at $i=0$, $R=4/D<C$. Thus a least counterexample must have
$$
 e_{i+1}\le U=\max\{s,\lceil sC/(C-R)\rceil-1\}.
$$
If $U<6$ or $RU<1$, there can be no further exception. Otherwise increase $i$ by one, replacing $R$ by $R-1/U$. Each step keeps an upper bound on the remaining density since the new task costs at least $1/U$. The exact cutoffs and verification counts are

| $D$ | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Maximum $k$ | 72 | 39 | 29 | 24 | 21 | 19 | 18 |
| Box nodes | 221 | 153 | 117 | 111 | 108 | 100 | 129 |

For each fixed $D,k$ the [small-width checker](../../scripts/calendars/check_deficiency_four_small.py) starts from sorted coordinate bounds $6\le e_j\le n+2(m+j-1)-1$. For a box with sorted upper endpoints $u_j$, the minimum exceptional density is $\sum_j1/u_j$. If the $j$th coordinate is at most $v$, cap every earlier coordinate at $v$ as well. These tests discard empty boxes and give stronger lower endpoints. When a range ends at $D$ or starts at $D$, that endpoint may be removed by the deficiency-three theorem.

The checker also tests whether a whole box admits a split. For the periodic split, the function $x/(1-sx)$ taking the reciprocal of an original deadline to its tightened reciprocal is convex for $0<x<1/s$. Bound each term by its chord on the coordinate interval, then distribute the available extra reciprocal mass in decreasing order of chord slope. Both deadline endpoints increase with the coordinate index, so the slopes decrease in that order. This yields an upper bound on the tightened density, with the last partial term rounded upwards. The [minimum-five proof](../small_minima/minimum_five.md#certifying-a-whole-box-of-sorted-deadlines) gives the chord formula. If a schedule can be verified for the box's lower endpoints, it covers the whole box by monotonicity. All other nonsingleton boxes are split into complementary integer intervals. The native [word generator](../../scripts/common_deadline/deficiency_four_words.cpp) proposes calendars. Python independently checks every label, first visit, return gap and multiplicity used to certify a box.

From `3-Visits/` the small-width certificate can be repeated with

```sh
g++ -O3 -std=c++17 scripts/common_deadline/deficiency_four_words.cpp -o /tmp/open-problems-deficiency-four-words
python3 -B scripts/calendars/check_deficiency_four_small.py --word-helper /tmp/open-problems-deficiency-four-words
```


## Widths 13 through 96

For each width the bound $(k-12)(D-12)\le84$ leaves finitely many counts starting at seven. In total there are 895 width/count pairs, including 391 with $k\ge13$. The [medium-width checker](../../scripts/calendars/check_deficiency_four_medium.py) used 24,376 box nodes across these pairs, with the same sorted-box proof and coordinate ceilings as the small-width checker. To find calendars it also tries the large-width words on these smaller inputs, and tries expanding a calendar found at a smaller width. It accepts an expanded calendar only after replaying its complete word at the actual deadlines. Consequently the box proof requires no assertion that a proposed word or scaling works at all smaller widths.

## All widths from 97 onwards

Here the core has at most twelve exceptions. The verification covers arbitrarily large $D$. For each $k=7,\ldots,12$ the [large-width checker](../../scripts/calendars/check_deficiency_four_large_k.py) encodes the entire row with the bounds
$$
 D\ge97,\qquad 1\le e_1\le\dots\le e_k\le3(D-4+k)-3.
$$
Use the [six-exception proof's difference constraints and Cauchy–Schwarz cuts](six_exceptional_tasks.md#certificates-on-the-remaining-fourteen-rows), substituting $r=4$ and the displayed $k$. A word with $k$ labels leaves four columns vacant in each of the first three rows. A word with $k+1$ labels leaves five columns vacant and gives the last label deadline $D$, so exactly one of the designated tasks moves. The remaining $D-5$ common tasks stay in fixed columns. To shorten the negative-cycle test, write $D=97+h$ and $e_i=1+x_1+\cdots+x_i$, where $h,x_i\ge0$. A cycle margin whose constant and coefficients are at least those of another margin can be negative only if that other margin is negative. The checker can therefore omit it without changing the failure criterion.

| $k$ | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|
| Words | 9 | 17 | 11 | 13 | 1 | 3 |
| Weight vectors | 14 | 17 | 20 | 11 | 7 | 5 |

For example take $D=104$, one exception $A$ of deadline 130 and six exceptions $B,\ldots,G$ of deadline 195. Their total density is $4/104$. Release one common task $H$ and leave columns $1,2,3,82,88$ free. On these columns and the tail use

| Row one | Row two | Row three | Tail |
|---|---|---|---|
| HHHAB | CDEFG | ABCDE | ABCDEFFGG |

The common task $H$ finishes on days 1, 2, 3. The visits to $A$ occur on days 82, 209 and 313. The six other exceptional tasks meet their deadlines, and the other 99 common tasks occupy fixed columns. The row certificates address every integer input satisfying the reductions, including ties and equality in the density bound.

The three width ranges cover every possible least counterexample. Equivalently, when the proof deletes an appendable suffix its three rounds can be restored after the smaller schedule. In particular an infeasible unit-density instance with a task of deadline 6 would have exactly one such task.

From `3-Visits/`, using the compiled word generator from the preceding command, run

```sh
python3 -B scripts/calendars/check_deficiency_four_medium.py --word-helper /tmp/open-problems-deficiency-four-words
python3 -B scripts/calendars/check_deficiency_four_large_k.py
python3 -B scripts/calendars/audit_five_exceptional.py --four-columns
```

The final command checks the six unbounded rows a second time by eliminating columns. The two encodings share the catalogue and the Z3 solver.
