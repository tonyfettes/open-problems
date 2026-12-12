# Three unoccupied columns and arbitrarily many exceptional tasks

**Theorem.** Suppose $d-3$ jobs have deadline $d\ge4$ and $k$ further jobs have sorted positive integer deadlines $e_1\le\cdots\le e_k$. If $\sum_i 1/e_i\le3/d$, the instance has a three-visit schedule for every $k$. The finite checks below handle $d\le15$ and reduce larger widths to at most nine further jobs. The last section covers those remaining counts.

Remove the last further job whenever $e_k\ge3(d-3+k)-2$. A solution of the reduced input extends by three consecutive visits to the removed job, whose first date is the stated threshold. Repeat. In a nonempty core put $C=3(d-3+k)-3$. Then $e_k\le C$ and $kd\le3C$, so
$$
               (k-9)(d-9)\le45 .
$$
For $d\ge10$, high-count cores satisfy $10\le d\le54$ and $10\le k\le9+\lfloor45/(d-9)\rfloor$. Low-count cores with $k\le4$ are covered by the [four-exception theorem](four_exceptional_tasks.md).

## Sorted boxes at fixed width and count

Use the same finite test for $10\le d\le15,\ 5\le k\le9$ and for every high-count core with $d\ge10$. The test starts with the box $1\le e_i\le C$ at each coordinate. For any box with sorted lower and upper bounds $l_i,u_i$, discard it if $\sum_i1/u_i>3/d$. Otherwise any input in the box whose $i$th period is at most $t$ satisfies
$$
       \sum_{j\le i}\frac1{\min(t,u_j)}+
       \sum_{j>i}\frac1{u_j}\le3/d .
$$
Take the least $t\in[l_i,u_i]$ satisfying this inequality as the new lower bound on $e_i$. The upper endpoint satisfies it because $u$ is sorted and passed the discard test. Each admissible input dominates the new vector of lower bounds componentwise.

Try constructing a full word for the common jobs and these new lower bounds. A verified word covers the whole box. If none is found, split an unfixed coordinate $i$ at an interior integer threshold $p$, into $e_i\le p$ and $e_i\ge p+1$. Sorting permits tightening all earlier upper bounds in the first child and all later lower bounds in the second. Both children decrease the number of integer vectors left in the box. The [checker](../../scripts/calendars/check_deficiency_three_finite.py) uses a common multiple of $d$ and $1,\ldots,C$ to evaluate all density inequalities exactly. It independently verifies every accepted word, whether the lower bounds themselves have density above or below one.

The 30 medium-width pairs use 311 verified box words; the numbers by width $10,11,12,13,14,15$ are $56,44,47,43,57,64$. The 182 high-count pairs use 184 verified box words.

## Arbitrary exceptional counts at widths five through nine

For $d=4$ there is a job of deadline at most four, so the [small-minimum theorem](../small_minima/small_minima.md) applies. For $5\le d\le9$ run the [prefix-tree certificate used for two unoccupied columns](deficiency_two.md#dle8) with $m=d-3$ root jobs, starting exceptional-density budget $3/d$, and the unchanged periodic threshold $5/6$. Since $3/d<5/6$, its most recent cut always bounds the next uncut period. The root jobs stay in every shorter prefix used in the minimality argument. The certification does not impose an upper bound on the input's original number of exceptional jobs.

| $d$ | Visited prefixes | Subtrees covered by a single verified word |
|---:|---:|---:|
| 5 | 2,012 | 1,740 |
| 6 | 6,160 | 5,170 |
| 7 | 18,956 | 14,470 |
| 8 | 48,089 | 32,789 |
| 9 | 104,555 | 63,485 |

Run `python3 -B scripts/calendars/check_deficiency_three_finite.py` to replay all prefix trees and box covers.

## The remaining counts at arbitrary width

For $d\ge16$, the bound above and the verified high-count boxes leave $k\le9$. For $k\le5$ use the [five-exception theorem](five_exceptional_tasks.md). Its proof covers its own three-column row directly.

For each of $k=6,7,8,9$ leave three columns free and put the $d-3$ common jobs in the other columns. Write one of the candidate words into the first $3k$ free dates, including dates after $3d$. The [large-width checker](../../scripts/calendars/check_deficiency_three_large_k.py) gives respectively 10, 4, 6 and 3 candidate words. It uses the difference constraints and density inequalities proved in the [five-exception certificate](five_exceptional_tasks.md), now with $r=3$ and $k$ exceptional deadlines. The only other assumptions in these four checks are $d\ge16$, sorted positive deadlines, and $e_k\le3d+3k-12$ from the core bound. In each row Z3 finds simultaneous failure of all words unsatisfiable. Nonnegative cycle weights give integer column positions for every integer input.

Thus every reduced instance is schedulable. Restore removed jobs in reverse order by placing each one's three visits at the end. Run `python3 -B scripts/calendars/check_deficiency_three_large_k.py` to repeat the four unbounded checks and replay example calendars.
