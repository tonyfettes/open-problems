# Density 1 suffices for minimum deadline at most 4

**Theorem.** A 3-Visits instance with minimum deadline at most 3 and total density at most 1 has a legal schedule. The number of tasks and of distinct deadlines may be arbitrarily large. The proof uses four schedule words as finite certificates. When the shortest deadline is 1 the density constraint allows just that one task.

## Starting all tasks one day earlier in a periodic schedule

Suppose tasks of integer periods $e_j$ have an infinite periodic schedule and $\sum_j1/e_j<1$. Cut at the end of a uniformly chosen day of the schedule period and renumber the next day as day 1. Task $j$ appears by day $e_j$. It appears exactly on day $e_j$ only if the two visits around the cut are exactly $e_j$ days apart and the cut falls at the start of that gap. Each such gap gives just one bad cut, so their proportion is at most $1/e_j$. The union of bad cuts over all tasks has proportion below 1. A common cut therefore makes every task appear by day $e_j-1$.

Give the first $i$ tasks $3i$ days. Tighten the other deadlines to $e_j=d_j-(3i-1)>0$. If $\sum_{j>i}1/e_j\le5/6$, Kawamura's theorem gives a periodic schedule. Start at the cut above, keep the first three visits per task, and compact. Appended to the prefix, each task first appears by $3i+e_j-1=d_j$ with return gaps at most $e_j$. [Kawamura, Theorem 1 and Section 1.1](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf)

## How prefixes cover inputs of arbitrary length

Sort deadlines in increasing order. Suppose the first $m$ entries have been read, with density $r$ and remaining capacity $R=1-r$. Suppose the next deadline is $D$, so all later deadlines are at least $D$. For every split position $1\le i\le m$ set $K=3i-1$. Skip this split if some deadline in the known suffix satisfies $d_j\le K$. Otherwise set

$$
h=\frac56-\sum_{i<j\le m}\frac1{d_j-K}.
$$

When $D>K$, the unread part has tightened density at most $RD/(D-K)$. Thus if $h>R>0$ and $D\ge\lceil Kh/(h-R)\rceil$, the split handles any subsequent extension. The first $i$ tasks have a schedule from their prefix's own certificate. If $R=0$ no continuation is needed either.

At each prefix check only integers $D$ from $\max(d_m,\lceil1/R\rceil)$ up to but strictly below the least available upper bound. Choosing $i=m$ always gives $h=5/6>R$ because the first entry contributes at least $1/3$ density. Start from a singleton prefix, verify its schedule at each node, then generate children in this range. Every input either ends at a verified prefix or is scheduled by the split construction the first time it reaches the cutoff.

| Minimum deadline | Prefix counts by increasing length | Total |
|---|---|---:|
| 2 | 1, 3, 5 | 9 |
| 3 | 1, 7, 36, 140, 522, 1925, 6200, 12932, 3701 | 25,464 |

## Four schedule certificates

Select any subset of letters from a row, delete every visit to the unselected tasks, and renumber the remaining days from 1. The largest of the three gaps for each letter, counting from day 0 to its first visit, is its minimum required deadline. Sort these values. If they are componentwise at most the sorted deadlines of an input, renaming letters in corresponding order gives a schedule for that input.

```text
AAABCDBECFBDGCHIEDFGEFHIGHI
AAABCDEBFGCHBDECFGDEHFGH
ABCABDABCDCD
AAADBCEFGBDCBEFCDGEFG
```

For example, the third row directly covers $(3,3,6,6)$. The letter subsets of the four rows cover every prefix in the table. The checker recomputes required deadlines from the original strings and generates the entire prefix tree with exact rational arithmetic. Run `python3 -B scripts/small_minima/check_small_minima.py` to reproduce the verification. [Certificate checker](../../scripts/small_minima/check_small_minima.py)

## Minimum deadline 4

**Further theorem.** Every unit-density instance with minimum deadline 4 is also schedulable. Keep the preceding split rule and add two estimates for subsequent tasks.

First, if the tightened minimum deadline is at least 4, the periodic scheduling guarantee improves from $5/6$ to $17/20$. At position $i$ record a pair $(C,b)$, either $(5/6,1)$ or $(17/20,4)$, requiring each tightened deadline to be at least $b$. As before set $K=3i-1$ and $h=C-\sum_{i<j\le m}1/(d_j-K)$. If $h>R$, every extension with $D\ge\max(K+b,\lceil Kh/(h-R)\rceil)$ admits the split. Take the minimum such bound over available splits and subtract one to get the largest next deadline $U$ still requiring examination. [The $17/20$ theorem for periodic schedules](https://arxiv.org/abs/2611.10624)

Second, one word can certify a prefix and all its unsplit extensions. First bound their maximum length by $N$. Start with current length $m$, residual density $R$, and deadline bound $U$. Stop if $U<d_m$ or $1/U>R$. Otherwise assume one task is added, set $R\gets R-1/U$, increase the length by one, and compute a new $U$ using only the $(17/20,4)$ split rule at the end of the new prefix. Here $R$ always bounds the actual remaining capacity above since one extension costs at least $1/U$. The new split rule's bound is nondecreasing in residual capacity, so $U$ also remains a valid upper bound. Every prefix here has remaining capacity at most $3/4<17/20$. The checker iterates to termination for each prefix.

Use the initial residual capacity $R$ to construct a vector of length $N$. Keep the known prefix and for $1\le j\le N-m$ take
$$
e_{m+j}=\max(d_m,\lceil j/R\rceil).
$$
This lower-bounds the corresponding deadline in any extension since the first $j$ new tasks contribute density at least $j/d_{m+j}$. If the vector has a schedule, deleting excess tasks and compacting certifies all unsplit extensions below the prefix. The auxiliary vector itself may exceed unit density. If no schedule is found for it, verify just the current prefix and continue with its actual children.

Replaying with exact rationals gives the table by prefix length. The verifier checks all dates in every schedule used. Finding a schedule for an auxiliary vector is only a sufficient condition for pruning the search.

| Length | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Prefixes checked | 1 | 13 | 101 | 598 | 2,522 | 7,097 | 9,142 | 4,855 | 547 | 36 | 16 |

For 20,622 prefixes a single auxiliary vector covered the whole subtree. Run `python3 -B scripts/calendars/check_prefix_subtrees.py 4` to independently recompute these counts and verify the schedules. [Minimum-deadline-4 checker](../../scripts/calendars/check_prefix_subtrees.py)
