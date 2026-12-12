# Density-one 3-Visits with at most one deadline below N−1

For an instance with N tasks and reciprocal density at most one, if at most one task has deadline less than N−1, all tasks can be scheduled three times. The exceptional deadline need not be close to N−1. The other deadlines are unrestricted above N−1. By the [previous construction](unit_short_deadlines.md), it suffices to handle one task A with deadline N−h, h≥2.

Let r count the short tasks, including A. Let S₁,…,S_(r−1) be the other short tasks, each with deadline N−1. Let b be the number of long tasks and c_j=d_j−N their positive excesses. All remaining tasks have deadline N. The density inequality is

    h/(N−h) + (r−1)/(N−1) ≤ Σ_j c_j/(N+c_j).               (1)

In particular b≥1, and r+b≤N.

## One long task

Write c for its excess. By (1), h<N−h and h+r≤c. Also h/(N−h)+(r−1)/(N−1)<1 implies (h+r−1)/(N−1)<1, giving h+r≤N−1. Choose the block columns 1,1+h,2+h,…,h+r. In three successive N-day rows place

    A A S₁ … S_(r−1)
    A S₁ … S_(r−1) Z
    S₁ … S_(r−1) Z Z

where Z denotes the long label. Keep all other labels in fixed columns. A's dates are 1,1+h,N+1, with gaps h and N−h. Every other short starts by N−1 and moves left by at least one column per row. Z first visits at N+h+r≤N+c and its remaining gaps are at most N. This is the unit-companion case of the [one-long construction](https://github.com/tonyfettes/open-problems/blob/a5d54532786d54af72559de3204faa37822411ac/3-Visits/notes/one_fast_one_slow.md#arbitrarily-many-short-tasks-and-a-single-long-deadline).

## All long tasks have deadline N+1

By (1), h<N−h, since b/(N+1)<1. Multiplying by N+1 shows b>r+h−1, so at least r+h longs are available. The construction uses length T=2r+h. We have T≤N. If T=N, the population bound forces b=r+h. But the same density lower bound becomes

    b ≥ r+h−1 + 2(r−1)/(2r+h−1) + h(h+1)/(2r) > r+h.

For the strict inequality, the amount by which the first fraction falls below 1 is (h+1)/(2r+h−1), which is smaller than the second fraction. Hence T≤N−1.

Use h early longs L₁,…,L_h, s=r−1 suffix longs B₁,…,B_s, and one additional long Z. Let the first two rows be

    A L₁ … L_h A B₁ S₁ B₂ S₂ … B_s S_s
    Z A L₁ … L_h S₁ B₁ S₂ B₂ … S_s B_s

For the third row, start Z,Z,L₁,…,L_(h−1). If s>0, place S₁,L_h, then Sᵢ,B_(i−1) for i=2,…,s, and end with B_s. If s=0, append L_h. Fill outside the block with any other tasks in fixed columns.

A's two gaps are h+1 and N−h. The first meets the deadline because h<N−h. The other shorts move left one position each row and start by T≤N−1. Each previously visited long moves right at most one position per row. Z's first date is N+1 and its two gaps are N and 1.

## Two or more long tasks, with one deadline at least N+2

If r≤N−3, select two long tasks X and Y with deadlines at least N+1 and N+2 respectively. These can be any qualifying pair. Use this block in the first r+2 columns of the N-day rows:

    A A A S₁ … S_s
    X Y S₁ … S_s X
    Y S₁ … S_s Y X

A is finished on day 3 with unit gaps. The other shorts start by r+2≤N−1 and their gaps are N−1. X starts on N+1 and has return gaps r+1,N. Y starts on N+2 and has return gaps N−1,r. All remaining tasks have deadlines at least N and stay in fixed columns.

The only other possibility is r=N−2 and b=2. Write P=N−1, D=N−h and label the two long deadlines M_X≤M_Y. Density gives

    1/M_X + 1/M_Y ≤ 2/P − 1/D = (2D−P)/(PD).

So D>P/2. Writing s₀=P−D=h−1>0, put Q=PD/(2D−P)=P+P s₀/(P−2s₀)>P+s₀. Then M_X≥Q and M_Y≥2Q. In particular M_X≥P+h and M_Y≥2P+1. Here use three P-day frames. Give the N−3 unit-short labels fixed columns other than 1 and h. Fill columns 1 and h respectively with AA, AX, and YX, then append XYY. A visits on days 1,h,P+1 and its gaps are h−1 and D. Both long first dates fit by the bounds just derived. X's return gaps are P and P+1−h. Y's return gaps are P+1 and 1, which fit. The calendar has 3P+3=3N days.

In particular, a density-at-most-one counterexample must have at least two deadlines at most N−2. The proof is for the specified family. The general 3-Visits conjecture remains open.

## Direct replays

The four construction branches passed 687,803 eligible profiles, including 389 at exact density one. The exhaustive part used N≤17, at most five long labels, and excesses 1 through 9. Another 22,000 seeded inputs used N≤500 and excesses up to 20N. Density was evaluated with exact integers. The replay then counted every visit and checked every first and return gap independently.

| Construction | Eligible | Exact density one |
|---|---:|---:|
| One long task | 1,506 | 7 |
| All long deadlines N+1 | 1,219 | 6 |
| Two selected long tasks with at least one slot outside their block | 682,851 | 372 |
| Two long tasks and N−2 short tasks | 2,227 | 4 |

For (3,4,6,6,12), with labels A through E in that order, an exact-density calendar is `AAABDCEBCDEBECD`. For the last branch, (2,3,12,12) has the calendar `AABADBCDBDCC`.

[Executable verifier](../../scripts/fixed_count/check_one_deep_short_deadline.mjs) · [Generalization of the two-long case to any number of shorter deadlines](two_long_deadlines.md)
