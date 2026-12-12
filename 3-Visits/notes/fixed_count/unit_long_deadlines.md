# Density-one 3-Visits when longer deadlines are N+1

For N tasks at density at most one, if every deadline greater than N equals N+1, three visits are possible. All shorter deadlines can be arbitrary and can repeat. This is the counterpart to the [arbitrary-long theorem with all short deadlines N−1](unit_short_deadlines.md).

Let r be the number of short labels A₁,…,Aᵣ, with deadlines N−hᵢ and h₁≥⋯≥hᵣ≥1. Let b count the labels with deadline N+1. The remaining deadlines are N. For r=0 use three identical rows. Otherwise put H=Σᵢhᵢ. Density gives

    b ≥ (N+1)Σᵢ hᵢ/(N−hᵢ)
      = H + Σᵢ hᵢ(hᵢ+1)/(N−hᵢ) > H.

Thus there are at least H+1 longs and the block of T=r+H+1 columns fits in N. Also h₁/(N−h₁)≤b/(N+1)<1, so h₁+1≤N−h₁.

## First-visit capacity

Write Hᵢ=Σ_{j≤i}hⱼ. The first short A₁ will use days 1,h₁+2,N+2. Every other short Aᵢ first visits in column pᵢ=i+Hᵢ+1. We need pᵢ≤N−hᵢ.

Suppose this inequality fails for some i≥2. Put k=hᵢ, so N≤i+Hᵢ+k. From the population bound and the contribution of the first i short labels,

    Hᵢ+k ≥ N−i ≥ b
      ≥ Hᵢ + Σ_{j≤i} hⱼ(hⱼ+1)/(N−hⱼ)
      ≥ Hᵢ + (k+1)Hᵢ/(N−k)
      ≥ Hᵢ + (k+1)Hᵢ/(i+Hᵢ)
      ≥ Hᵢ+k.

The last inequality follows from Hᵢ≥ik. All inequalities must be equalities. Any further short label would contribute strictly, so r=i. Also h₁=⋯=hᵣ=k, b=k(r+1), and N=r+b. No deadlines equal N. In this boundary case repeat groups of k long slots followed by a short slot, cycling separately through the long and short labels. The short recurrence is (k+1)r=N−k and the long recurrence is (k+1)(r+1)=N+1. Every first visit meets its deadline. Keep three visits of each label and compact.

## Three-row construction

Use a group Gᵢ of hᵢ distinct long labels for each short Aᵢ and one additional long Z. No group overlaps another. The first two N-day rows place the following labels in the first T columns:

    A₁ G₁ A₁ G₂ A₂ G₃ A₃ … Gᵣ Aᵣ
    Z  A₁ G₁ A₂ G₂ A₃ G₃ … Aᵣ Gᵣ

In the third row, put Z in both columns 1 and 2. For i=2,…,r, swap Aᵢ to the left across the last hᵢ labels of G_(i−1). The groups are long enough since h_(i−1)≥hᵢ, and the swap ranges are disjoint. Keep the same fixed columns outside the block in all three rows.

A₁ has gaps h₁+1 and N−h₁. Each other short moves left hᵢ columns in each transition, giving its required gap N−hᵢ, and its first visit was checked above. Each already-visited long shifts right exactly one column in the second row and by at most one in the third. Z's first date is N+1 and its gaps are N and 1. This is a 3N-day calendar with exactly three visits to each task.

## Four consecutive deadlines

Suppose every deadline belongs to {d,d+1,d+2,d+3} and density is at most one. This forces N≤d+3. If N≤d+1, every deadline is at least N−1, covered by the earlier theorem. If N=d+2, the only possible deadline above N equals N+1, covered here. If N=d+3, density requires every deadline to equal N. This proves the density-one guarantee for every instance within four consecutive deadlines. The full conjecture remains open.

## Exact replay

The verifier passed 1,240,841 eligible profiles. This includes 236 with exact density one, 1,208,813 with unequal short deadlines, and 49 where the periodic equality construction was required by a failed first-column bound. The exhaustive grid used N≤50, at most eight short labels, and deficits at most nine. The seeded supplement used up to 1,000 tasks. The verifier uses exact reciprocal arithmetic and checks each calendar's first and subsequent waits independently.

At N=14 take deadlines (10,12,12,15×11), with density one. The first three labels A, B and C are the short tasks. An exact replay gives

    A D E F G A H I B J K C M N
    L A D E F G B H I C J K M N
    L L D E B F G C H I J K M N

[Executable verifier](../../scripts/fixed_count/check_unit_long_deadlines.mjs)
