# Monotone defect: a prefix-background frontier and the minimum-class promotion lemma

[Retained-pair exchange](hall_retained_date_exchange.md) · [One-defect calendars](hall_vacancy_transport.md) · [Minimum tightening](hall_minimum_step.md)

Base: `77fc3b5bef5d5cf9b50d7d0cbfb6d48264e2efca`. The prefix-background criterion, legal-pair improvement lemma, short-window obstruction and counterexample to legal-pair-only strict promotions below are analytic. The strengthened minimum-defect and legal-pair escape conjectures are finite evidence only. No density-one theorem for arbitrary task counts is claimed.

## 1. Exact monotone promotion with a prefix background

A one-defect calendar has one extendable pair X, n-1 complete legal triples and one hole. A pair x<y is called a **legal first pair** when x<=d and y-x<=d. Its physical extension interval is [1,min(T,y+d)], with its own two dates excluded. Other extendable pairs may have nonprefix intervals.

Fix the current deficient pair of X. For a prospective target Y, select any two of its three current dates, and for every other full label retain its first two chronological dates. Remove all 2n reservations and index the n remaining slots in increasing order, S=(s_1,...,s_n). The flexible domains W_X,W_Y are intervals in this slot order, possibly empty. All other flexible jobs have prefix domains [1,c_i]. There is a matching of size n-1 with X unmatched given by the old calendar, so the background of the n-2 jobs other than X,Y is feasible.

Write C(j)=#{i not in {X,Y}: c_i<=j}, and p=max{j in [0,n]: C(j)=j}. (In this background p<=n-2.)

**Theorem.** It is possible, using only fixed-pair full-label swaps and hole transports followed by one transfer X->Y, to make Y the deficient label iff

    W_X intersect W_Y intersect {p+1,...,n} is nonempty.            (1)

In particular, if d_Y>=d_X, every such preparation and transfer is monotone. To test all possible target pairs needs only three charts per target. No Hall witness enumeration is needed.

**Proof.** For a slot u in the intersection, the other n-2 jobs must be matchable without using u. The sorted-prefix matching criterion is exactly

    C(j) <= j - 1_{u<=j}    for every j.

Because the background is already feasible, the criterion holds iff u>p. Match these background jobs outside u and match Y at u. Both the initial matching and this prepared matching saturate exactly the full labels and leave X unmatched. By the fixed-pair reconfiguration lemma, their symmetric difference can be implemented with full-label swaps and hole transports only: the unmatched-job endpoint never changes, so all nontrivial paths have slot endpoints, and alternating cycles split into 4-cycles. The transfer of u now completes X and removes Y's flexible visit. Conversely any such preparation and transfer gives a background matching outside a common slot u, implying (1). QED.

The corresponding direct-completion criterion uses first pairs of *all* full labels. With C(j) counting all n-1 prefix jobs and p the last tight prefix, a completion preserving these pairs exists iff W_X meets {p+1,...,n}. It can be realized by hole transports ending in the insertion into X, without ever changing the deficient label.

**Corollary (jumping over shorter core jobs).** In the chart with every full label retaining its first pair, assume W_X is nonempty and the chart has deficiency one. Its minimum Hall witness K is a prefix [1,k] of S. For any other core job Y, it is possible to transfer directly X->Y after fixed-pair preparations iff W_X and W_Y intersect.

Indeed K must contain X, which is the only currently unmatched job. If W_X is nonempty then K contains some other job as well, because one nonempty domain cannot overload a set. That other domain is a prefix. The minimum witness is an interval in slot order by the interval Hall argument, so K is a prefix. Write W_X=[l,r] and W_Y=[1,c]. Both cutoffs r,c are at most k. If the domains intersect take u=min(r,c). For each j<k the original number of domains wholly in [1,j] is at most j, by minimality of K; for j>=k it is at most j+1 by deficiency one. For j>=u and j<k, deleting X and Y removes at least one counted domain, and for j>=k removes both. For j<u no capacity is lost. Thus the background fits outside u and (1) applies. Necessity is immediate. When X also retains a legal first pair, all nonempty core domains are prefixes and the intersection condition is automatic for every core job Y. This bypasses lower-deadline intermediate unmatched jobs in an ordinary augmenting path. It does not imply that any chosen higher-deadline target outside the core can be reached, or that an arbitrary pair switch satisfies (1).

## 2. A constructive improvement of a legal deficient pair

Let the current deficient task X have deadline D and legal first pair x<y, with m_D tasks of deadline D in the entire profile. Put b=y+D. At least one of the following *sufficient alternatives* can always be supplied:

1. Fill X at the hole or transfer directly to a label of deadline >D.
2. With at most two transfers between deadline-D labels, obtain a legal first pair of second date strictly greater than y.
3. The D-day window (y,b] lies in the calendar and contains at least D-m_D+1 visits belonging to labels with deadline <D.

**Proof.** If (1) is unavailable, b<T (otherwise the hole is an extension date), and every date in [1,b] belongs to a label of deadline <=D. In particular every date of (y,b] is occupied by a full label of deadline <=D. We show that in the absence of (2) each of the other m_D-1 deadline-D labels contributes at most one date to this window.

* If y>=D, each full deadline-D label starts by y. If it has both second and third visits in (y,b], take its third visit. The new deficient pair is its first and second visits, legal and with second date >y. Thus absent (2) each contributes at most one date.
* If y<D, let (f,s,t) be a full deadline-D label. If s<=D and t>y, taking f gives the legal pair (s,t) with larger second date, since f<=D<=b. Hence any label with s<=D has all visits by y. For the remaining labels s>D, if t<=b take t, leaving the legal pair (f,s) with s>y. So t>b. Such a label can contribute two dates in (y,b] only if y<f<=D<s<=b. Transfer f from it to X, completing X. The new deficient pair (s,t) can take the old date y of X: y<=D, s-y<=D by s<=b, and t-s<=D. The original X is then deficient again with pair (x,f), legal since x<y<f<=D, and with f>y. These two equal-deadline transfers establish (2).

Counting the D occupied dates gives (3). QED.

The proof gives a deterministic linear scan of the current partial calendar (or its task triples). Iterate (2) while it applies, because y grows strictly and y<=2D for a legal first pair. This needs at most 2(2D-y) preparatory transfers. The hole never changes and every intermediate deficient label has deadline D, although the intermediate pair in the two-transfer step may be late.

**Minimum-class promotion theorem.** If D is the minimum deadline and rho<=1, then m_D<=D and (3) is impossible because there are no shorter labels. Therefore the iteration either completes the calendar or strictly raises the deficient deadline in at most 2(2D-y)+1 operations. No swaps or hole transports are needed during this phase. This holds for every legal-first-pair partial calendar at the minimum deadline, not only tightening images. It is a promotion theorem, not an escape theorem: the newly deficient pair at a larger deadline can be nonprefix, and its later escape remains open.

**Density obstruction at higher levels.** In a plateau of deadline D with no reachable completion or strictly upward edge (for example, a maximal reachable deadline among states of a nonescaping start), if a legal-first-pair state exists, maximize y among states reachable at that same deadline and with a legal first pair. The preceding lemma then gives a specific window with

    L((y,y+D]) >= D-m_D+1 > D * sum_{d_i<D} 1/d_i,              (2)

where L counts visits of shorter labels. The last inequality follows from rho<=1, including the m_D tasks of deadline D. Thus a legal-pair plateau forces a strictly excessive shorter-label load on the window, not just an arbitrary Hall obstruction. For instance, if every shorter deadline is <=D/3, each shorter task contributes at most three visits <=D/d_i, contradicting (2). The same argument applies if each shorter label is either of deadline <=D/3, or of deadline <=D/2 and <=y: in the latter case its first visit is at most y and at most two later visits remain. These are sufficient conditions for progress at a legal-pair state; they do not force every promoted pair to be legal. A general proof would have to handle nearby shorter deadlines by full swaps/hole transports, or establish another invariant avoiding their overload.

## 3. Strict promotions cannot always preserve legal first pairs

Take d=(2,4,4), density exactly one. A genuine one-unit relaxation has triples

    X=(1,2,5), B=(3,6,7), C=(4,8,9)

with relaxed d_X=3. Tightening and deleting 5 gives X=(1,2), with hole 5. Suppose strict promotions are permitted only when the new deficient pair is a legal first pair. At the initial deadline 2 there is no other equal label, and X can extend only on dates 3,4. Both complete deadline-4 labels must start by day 4, while X holds 1,2. Thus the dates 3 and 4 remain distinct first visits under *every* full swap and hole transport that leaves X deficient. The hole cannot enter them, and neither full label can have its middle date <=4. Taking one of their first dates therefore leaves a late pair. No allowed strict promotion or completion is possible. This is a structural obstruction, not merely a search cutoff.

Ordinary monotone escape takes three operations:

    X takes B's 3       X=(1,2,3), B=(6,7), C=(4,8,9), hole=5;
    X moves 2 to 5      X=(1,3,5), B=(6,7), C=(4,8,9), hole=2;
    B takes the hole    X=(1,3,5), B=(2,6,7), C=(4,8,9).

The deficient deadline rises 2 -> 4 and never decreases. Thus a successful proof cannot simply require legal first pairs after every increase. The restricted search also found 26 failures among the 2,131 n=3 tightening images and 171 among 13,386 n=4 minimal-profile tightening images. The example above is sufficient to refute the restriction.

A weaker tested restriction is that a strictly promoted pair has at least one extension date <=d_new+2. It did not lose any additional states on the tested n=3 (minimum<n) and n=4 minimal (minimum<n) profiles, but no general proof is claimed. This observation is not needed for the analytic results.

## 4. Full effective four-task search

Use the enumeration and reverse BFS of the previous two notes. This time enumerate every admissible effective deadline profile with 2<=min d<n, not merely the componentwise-minimal profiles. The cap 3n-2 represents any actual deadline at least the cap. If a cap label is present, the uncapped density must be strictly below one; if none is present, compare density exactly. Capped labels are indistinguishable for schedule legality and if a deficient label is capped it can immediately fill the hole, so replacing actual capped deadlines by one effective value does not create a false monotone escape. Equal effective labels are quotiented by relabeling. Profiles with min>=n do not occur as nontrivial shortest tightening targets and are excluded from this enumeration. Counts include the final insertion in distances.

| n=4, 163 profiles | states | not reaching completion monotonically |
|---|---:|---:|
| All partial calendars | 26,115,690 | 1,036 |
| Deficient deadline equals the minimum | 13,222,330 | 0 |
| Deficient pair is a legal first pair | 11,778,143 | 0 |
| Actual failing one-unit tightening images | 1,764,532 | 0 |

Maximum distance of an escaping state: 10; maximum among tightening images: 8. Nonlegal gap pairs: 6,800,618 states; late pairs: 7,536,929 states. All 1,036 nonescaping states have nonminimum deficient deadlines and nonlegal first pairs. The search is exhaustive for the stated effective profile family, not for arbitrary n. The stronger minimum-defect conjecture (every extendable pair of a shortest label escapes) and the stronger legal-first-pair conjecture (at any deficient deadline) are supported, not proved. The promotion lemma only establishes the first stage when the deficient pair is legal.

The actual completed four-task search used the following disjoint profile ranges (one-based enumeration order):

| Range | states | tightening images | misses (all) |
|---|---:|---:|---:|
| 1--30 | 2,047,415 | 130,865 | 430 |
| 31--85 | 5,010,242 | 427,436 | 570 |
| 86--130 | 6,830,637 | 387,017 | 36 |
| 131--143 | 4,692,039 | 301,186 | 0 |
| 144--153 | 3,985,754 | 269,109 | 0 |
| 154--163 | 3,549,603 | 248,919 | 0 |

Reproduce from repository root:

```sh
c++ -O3 -std=c++17 3-Visits/scripts/hall_exchange/check_hall_monotone_frontier.cpp -o /tmp/frontier
/tmp/frontier 4 all 1 30
/tmp/frontier 4 all 31 85
/tmp/frontier 4 all 86 130
/tmp/frontier 4 all 131 143
/tmp/frontier 4 all 144 153
/tmp/frontier 4 all 154 163
c++ -O3 -std=c++17 3-Visits/scripts/hall_exchange/check_hall_monotone_legal_pairs.cpp -o /tmp/legal-pairs
/tmp/legal-pairs 3
/tmp/legal-pairs 4 minimal
python3 -B 3-Visits/scripts/hall_exchange/check_hall_monotone_prefix.py
python3 -B 3-Visits/scripts/hall_exchange/check_hall_monotone_promotion.py
```

The independent subset-matching script checks the rank characterization on 41 feasible prefix backgrounds and 8,420 pairs of intervals, and the core-jump statement on 233 nonempty deficient charts (717 core transfers) through five flexible jobs. It also exhaustively verifies the legal-pair-only trap (54 labeled partial states reachable under the restriction) and ordinary monotone escape. The constructive promotion script checks 49,396 randomly generated density-at-most-one starts, which happen to finish or directly promote; explicit one- and two-transfer regressions exercise both nontrivial analytic moves. The proof uses neither test.

## 5. Next target

The new route is to handle the late/gap pairs created during a strict promotion, while preserving monotonicity. The full four-task search suggests two useful targets: all minimum-defect states escape, and all legal-first-pair states escape even above the minimum. For the latter, (2) identifies a concrete shorter-class occupancy problem; for the former, the initialization need not be tracked if the stronger conjecture is proved. The prefix-background criterion provides an exact test for each higher-deadline target, including those whose new pair is not legal. None of the results yet guarantees escape at all higher levels, or rules out a larger true tightening counterexample.
