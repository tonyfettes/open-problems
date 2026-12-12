# 10-Visits at density 53/60: several complete branches

Let (C=53/60=5/6+1/20), and let (S=37/42) be the closed 10-visit guarantee obtained by truncating the repository's [11-visit schedules](https://github.com/tonyfettes/open-problems/blob/33016fa849138a91cf9d266172f58ac3cb7071dc/k-Visits/notes/k_visits_11.md) and checking their endpoint separately. In the branches below, every list of density at most (C) is 10-visit schedulable except the known endpoint ((3,4,4,20)). This closes **minimum 2**, **at least two threes**, **the prefix (3,4,4)**, and **minimum at least 151**. It does not close the full interval ([37/42,53/60]).

## A useful retirement rule

If a periodic head reserves odd days for a task of deadline 2, its 10th visit is on day 19. Keep all head tasks on their original periodic dates until their quotas, and put each tail task on 10 consecutive *odd slots*, in deadline order. If the tail density is strictly below (1/20), its (j)th deadline (d_j) satisfies (d_j>20j), so its first visit on day (20j+1) is legal. Every return gap is 2. The strict inequality matters. Other unused slots can be compacted.

A periodic mask with free slots at most (h) days apart and its first free slot by day (h) gives virtual deadline (⌊d/h⌋). For a free stream comprising the multiples of 8 **except** every (p)th such multiple, use

`v_p(d) = floor((p - 1) * floor(d/8) / p)`.
Any (v) consecutive free steps span at most (⌈pv/(p-1)⌉) raw eight-day steps, and the first (v) slots obey the same upper bound. These latest-first and return bounds justify the compression.

## Minimum deadline 2

A second 2 is impossible. With a 3, the [two-prefix proof](https://github.com/tonyfettes/open-problems/blob/33016fa849138a91cf9d266172f58ac3cb7071dc/k-Visits/notes/k_visits_14.md#two-exceptional-prefixes-for-every-quota-from-four-onwards) applies at (k=10,b=20): even the triple ((2,3,20)) is feasible, and larger tails are covered by its auxiliary deadlines 21 and 40.

If neither 3 nor 5 occurs, reserve the odd days for the 2. On even days, (d/⌊d/2⌋ ≤ 9/4) except at 7, where there is an excess of (1/84) above the bound ((9/4)/d) on the reciprocal. There can be at most two sevens. With zero or one, the compressed density is at most (69/80+1/84<S). With two sevens, reserve the phases (2,4 mod 6) for them; the raw tail budget is (41/420). If there is no 11, all remaining deadlines are at least 12 and multiples of six have transformed density at most ((17/2)(41/420)<5/6). If an 11 occurs, serve it at (0 mod 6), leaving (31/4620<1/20) for the odd-slot retirement rule.

Now assume the second deadline is 5 and there is no 3. Denote the first two tasks by (A,B); their density is (7/10). In every construction below (A) occupies the odd dates while active and (B) occupies (2 mod 4).

- **A 6 or 7 occurs.** Use `ABAC` with that task as (C). The leftover density is at most (17/420<1/20), so retire (A) and use the released odd slots.
- **A 10 occurs, with neither 6 nor 7.** Use (4 mod 8) for the 10; the raw budget left is (1/12). If the next deadline (e) is at most 28, then (e ≥ 12) and `ABACABAD` handles the head. Its remaining density is at most (1/12-1/28=1/21<1/20). Otherwise the multiples of eight give transformed density at most ((31/3)(1/12)<S).
- **An 11 occurs, with none of 6, 7, 10.** Use (4 mod 8) for the 11, leaving (R=61/660). With a next deadline (e ≤ 22), use `ABACABAD` as above; (e ≥ 11), and (R-1/22<1/20). For (e ≥ 40), use the multiples of eight for all remaining tasks; ((47/5)R<S). For (23 ≤ e ≤ 39), put (p=⌊e/8⌋). If there is no additional task (f), the periodic head is immediate. Otherwise use the following table.

| (p) | largest possible (e) | bound (F) for (f) | largest (d/v_p(d)) for (d>F) |
|---:|---:|---:|---:|
| 2 | 23 | 127 | (143/8) |
| 3 | 31 | 63 | (87/6) |
| 4 | 39 | 55 | (79/6) |

If (f ≤  F), the two tasks (e,f) alternate on the multiples of eight. This meets both deadlines (first dates at most 16 and gaps 16), and (R-1/e-1/f<1/20) in all three rows. If (f>F), allocate every (p)th multiple of eight to (e), and use the compressed deadline (v_p(d)) on the other multiples. Multiplying the last column by (R-1/e) gives less than (S). The ratio bounds need only the next (8p) integer deadlines: in a fixed residue class, (d) rises by (8p) and (v_p(d)) by (p-1), making the ratio nonincreasing.
- **None of 6, 7, 10, 11 occurs.** With no 15, use the multiples of four; the ratio is at most (19/4) and transformed density at most (209/240<S). With **one 15**, the remaining raw budget after the 15 is (7/60). If an additional deadline (e ≤ 14) occurs, use `ABACABAD` for the head and release odd days, since (e ≥ 8) and (7/60-1/14<1/20). Otherwise the remaining deadlines are at least 16. If no 19 occurs, the four-day ratio is at most (23/5); with one 19, account for its exact cost (1/4) and use (23/5) for the rest. Both upper bounds, including the 15's cost (1/3), are below (S). With two 19s, rotate ((15,19,19)) on multiples of four (period 12), and use the released odd slots since (7/60-2/19<1/20). Three 19s do not fit. With **two 15s**, the remaining raw budget is (1/20). If the next deadline (e) is 20–23, use `ABACABADABAE` for the head; the leftover density is strictly below (1/20). If it is at least 24, use `ABACABADABA*`: the stars are multiples of twelve, with virtual density at most ((35/2)(1/20)=7/8<S). Three 15s do not fit.

After compression, use the known closed guarantee (S) (or the perpetual (5/6) bound where specified) for 10 visits and compact unused dates. This proves the entire minimum-2 branch without using the unknown 10-visit guarantee at (C) inductively.

## Minimum 3: two threes, or the prefix (3,4,4)

With two threes there is no 4. If a 5 occurs, repeat `ABC` ten times; the rest has density at most (1/60), so deadline-ordered ten-day blocks beginning at day 31 fit. Without a 5, all other deadlines are at least 6. Reserve two days in three for the threes. The compressed density is at most (4(C-2/3)=13/15<S).

For the prefix ((3,4,4)), the same [two-prefix proof](https://github.com/tonyfettes/open-problems/blob/33016fa849138a91cf9d266172f58ac3cb7071dc/k-Visits/notes/k_visits_14.md#two-exceptional-prefixes-for-every-quota-from-four-onwards) applies. The sole exception is ((3,4,4,20)). An independent countdown search rejects quota ten at this endpoint in 3,174 reachable memo states and finds words for ((3,4,4,21)) and ((3,4,4,21,40)).

## Minimum deadline at least 151

Use logarithmic buckets of width (h=3/25), with a uniform shift (t ∈ [0,h)), boundaries (a) and (a e^{t+jh}) for (j ≥ 0). In each nonempty bucket use its smallest *actual* integer deadline as its representative. Write (L=(e^h-1)/h). The expected rounded density is at most (CL-(L-1)/a): the expected rounding factor for every original deadline is at most (L), and a designated shortest task never changes. Charge one additional reciprocal per nonempty bucket. The first costs (1/a), and all later costs together have expectation at most

`(1/(a h)) ∫₀ʰ Σⱼ≥₀ exp(−t−j h) dt = 1/(a h)`.
Thus the combined expected rate is at most (CL+(2+1/h-L)/a). At (a=151) it is below (0.999915), and decreases for larger (a). This bound can be verified with rational Taylor bounds for (e^{3/25}). A bucket of (m) tasks and integer representative (d) receives rate ((m+1)/d). Use the [service-window bipartite matching](https://github.com/tonyfettes/open-problems/blob/33016fa849138a91cf9d266172f58ac3cb7071dc/k-Visits/notes/k_visits_15.md#minimum-deadline-at-least-240): order its matched days and rotate the (m) labels. The first visits and gaps are at most (d). This works for any finite quota, not only ten.

The [exact endpoint and arithmetic regression](../../scripts/ten_visits/partial.py) is independent of the later tree certificates. See the [status summary](k_visits_10.md) for the complete list of branches proved since these base constructions.
