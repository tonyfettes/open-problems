# Two unoccupied columns and arbitrarily many exceptional jobs

**Theorem.** Let $d\ge3$. An instance with $d-2$ designated jobs of period $d$ and any number of jobs of arbitrary positive integer periods $e_1\le\cdots\le e_k$ has a three-visit schedule whenever
$$
                  \sum_{i=1}^k\frac1{e_i}\le\frac2d.
$$
The exceptional periods can be smaller than $d$, equal to one another, or arbitrarily large.

Repeatedly remove an exceptional job with period at least $3(d-2+k)-2$. It can be appended at the end when restoring jobs. In the remaining nonempty core,
$$
 c=3(d-2+k)-3,\qquad e_k\le c,\qquad (k-6)(d-6)\le18.
$$
The last bound follows from $kd\le2e_k$. These are the [general core bounds](deficiency_reduction.md). A core with $k\le3$ has at most $d+1$ jobs. At most one of its periods can be smaller than $d$ by the density bound, so the [second-smallest-deadline theorem](../fixed_count/second_minimum.md) applies.

## All $d\ge9$ and $4\le k\le6$

Here $e_k\le3d+9\le4d$. Set $b_i=\lfloor8e_i/d\rfloor$. Necessarily
$$
 4\le b_1\le\cdots\le b_k\le32,\qquad
 \sum_{i=1}^k \frac8{b_i+1}<2 .
$$
For each componentwise minimal integer profile satisfying this strict inequality, look for a word with six jobs of period 8 and further jobs of periods $b_i$. The [checker](../../scripts/calendars/check_deficiency_two.py) enumerates all sorted profiles in $[4,32]^k$ using integer arithmetic. A profile passing the inequality is minimal exactly when lowering any one coordinate while preserving the ordering and the lower bound violates the inequality. For $k=4,5,6$ the numbers of minimal profiles are respectively 232, 1,037 and 2,142. Except for $(15,15,15,16)$, the checker generates an actual word for each and verifies the three visits and all gaps for every label.

Given one of these words, embed its day $t$ into day $\lceil td/8\rceil$. A gap of at most $b_i$ days becomes at most $\lceil b_i d/8\rceil\le e_i$ days, including the first gap from day zero. The eight phases in every row of $d$ days reserved to this embedded calendar leave $d-8$ other phases. Assign one new ordinary job to each such phase in three rows. Together with the six embedded ordinary jobs this gives all $d-2$ required ordinary jobs. The embedding is valid also when the word extends past its third row. Remove empty dates. A certified minimal profile covers every coordinatewise larger profile.

For the remaining profile it suffices to handle all four-job inputs with $e_1\ge15d/8$. Put $w=\lfloor d/8\rfloor$, so $e_i\ge2d-w$. Set
$$
    p=w+1,\qquad q=p+\max(1,2d-e_3).
$$
Then $q\le 2w+1\le d-w$. Pin the short jobs to all columns except $p,q$. Put the two longest jobs in these columns in rows one and three. When $e_3\ge2d$ use the same order in both rows. Otherwise put $e_4$ first in row one and swap the order in row three. The job $e_3$ gets a gap of exactly $e_3$, and $e_4$ gets a gap of $2d+(2d-e_3)$. The harmonic-arithmetic mean inequality gives $\sum_i e_i\ge8d$, hence $e_4\ge 8d-3e_3$ in this case. Put the two shorter jobs $Y$ in the vacant columns in row two. After the three rows append $Y,X,Y$, where $X$ uses the order of the two longest jobs in row three. The $j$th member of $Y$ occupies column $s_j$ with $w+j\le s_j\le d-w$. Its first date $d+s_j$ and its next gap $2d+j-s_j$ are at most $2d-w$; its final gap is 4. The final gap of any $X$ is $d+2+j-s_j\le2d-w$. This constructs all cases above the remaining profile.

## All $d\ge9$ and $k\ge7$

The core bound restricts $9\le d\le24$ and $7\le k\le6+\lfloor18/(d-6)\rfloor$. For the $i$th exceptional period,
$$
 \frac{i}{e_i}+\frac{k-i}{c}\le\frac2d,\qquad
 e_i\ge \left\lceil\frac{idc}{2c-(k-i)d}\right\rceil .
$$
For each of the 31 possible pairs $(d,k)$, the checker generates a full schedule using these coordinatewise lower bounds as the exceptional periods. Therefore each such schedule covers all cores with that pair, including those in which all the bounds are strict.

## $d\le8$

For $d=3,4$ at least one task has period at most 4 and the [small-minimum theorem](../small_minima/small_minima.md) applies. For $d=5,6,7,8$, use the prefix-tree certificate from that proof with all $m=d-2$ designated jobs present at the root. The exceptional jobs are read in increasing order. The following describes exactly which continuations the checker inspects.

After any $j$ exceptional periods, try cutting after the $m+j$ known tasks with shift $s=3(m+j)-1$. If the remaining jobs have periods above $s$ and their density after subtracting $s$ is at most $5/6$, a periodic schedule supplies their three visits after this prefix, including the one-day improvement in first visits proved in [the prefix-cut lemma](../small_minima/small_minima.md). A least counterexample at the chosen $d$ cannot admit any such cut, since the shorter prefix contains all its designated jobs.

At a node, write $R=2/d-\sum_{i\le j}1/e_i$. For an earlier cut, let $a=5/6$ minus the already known part of the tightened tail density. All unseen periods at least $t>s$ have tightened density in total at most $Rt/(t-s)$. Whenever $a>R$, all choices of the next period at least $\max(s+1,\lceil sa/(a-R)\rceil)$ can therefore be discarded. The most recent cut has $a=5/6>R$, so there is always a finite upper bound $U$ on the next period.

For efficiency, the checker first bounds the total number of additional uncut jobs. For each proposed next job, subtract $1/U$ from the remaining density budget and compute the next $U$ using the new cut; stop once even $1/U$ exceeds the budget or $U$ is below the last known period. These are upper bounds on future budgets and periods, as the cut threshold increases with the budget. If at most $t$ jobs can still occur, the $h$th future period is at least $\max(e_j,\lceil h/R\rceil)$, with $e_j=1$ at the root. When a single word for the known jobs and all $t$ of these lower bounds passes verification, dropping unused labels covers every uncut continuation. Otherwise verify the prefix itself and branch on every remaining possible next period. Earlier cuts are kept with their adjusted margin whenever their tightened periods remain positive.

| $d$ | Visited prefixes | Whole subtrees covered by one word |
|---:|---:|---:|
| 5 | 257 | 214 |
| 6 | 522 | 427 |
| 7 | 1,159 | 845 |
| 8 | 2,026 | 1,437 |

All needed words are checked by reconstructing actual visit dates. Run `python3 -B scripts/calendars/check_deficiency_two.py` from the `3-Visits/` directory to replay the certificate.
