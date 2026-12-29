# One circular block per deadline still forces unbounded anchor deficiency

Take the supported-anchor family with 4s labels of deadline 9s (S), s of deadline 10s (M), and 5s of deadline 11s (L). Its density is ρ=989/990. Regard the ordered middle dates as a circle, and require all labels of each deadline to be contiguous on that circle. This permits any permutation of the three blocks, and one group may wrap around the ends. Even with this relaxation, every supported choice has deficiency at least ceil((3s+floor(s/45))/2). At s=1,2,3,4 the exact minima are 2,3,5,6. This leaves unrestricted supported initialization open. [Earlier quadratic inversion result and unrestricted witness](hall_anchor_inversions.md)

## The Hall certificate

Write U=ceil(22ρs)=22s−floor(s/45), V=ceil(20ρs), and W_S=ceil(18ρs). For any supported middle m at deadline d, the middle interval is {m}, the first-job interval is [max(1,m−d),min(d,m−1)], and the third-job interval is [m+1,min(30s,m+d)]. Every supported middle lies at or after 8s+1. If the last group is S, [1,W_S] contains all 10s middles and all 10s first jobs, which forces D≥2s. Any order with the entire L group before the entire S group is infeasible: it would require 9s distinct middles between floor(11ρs)+1 and ceil(18ρs), an interval of at most 8s dates.

In all other legal words, the S labels form one linear block. Let x be its last middle. Use the following table, with W a bound on all middles and q the number of M or L labels before S. A repeated letter marks the two pieces of a wrapping block.

| Order | W | q | h | ℓ |
| --- | --- | --- | --- | --- |
| S M L | U | 0 | 0 | 10 |
| S L M | V | 0 | 0 | 11 |
| M S L | U | s | 6 | 11 |
| M S L M | V | size of the first M piece | 6 | 11 |
| L S M L | U | size of the first L piece | 7 | 10 |
| L M S L | U | size of the first L piece plus s | 6 | 11 |

For each row, the q longer labels preceding S have third windows ending by x+hs. This follows from the 4s short middles between those earlier middles and x. In the last row the initial L piece additionally precedes the s middle-deadline anchors. Every longer label following S has a first-job window beginning at or after x−ℓs+1. For the S M L and L S M L rows, the final L labels have at least s middle-deadline labels between them and x, which permits ℓ=10. These facts depend on distinctness and order alone.

First use [1,max(W,x+9s)]. It contains all firsts, all middles, all 4s short thirds, and the q earlier long or medium thirds, since h≤9. Thus

    D ≥ min(24s+q−W, 15s+q−x).

Next use [A,B] with B=max(W,x+hs) and A=min(x−ℓs+1,B−18s+1). All middles and all q earlier thirds lie within this interval. Every shortest label contributes one outer visit: its third if m≤B−9s, otherwise its first. Each of the other longer labels contributes its first. Hence this interval contains at least 20s jobs and gives

    D ≥ min(x+(20−ℓ)s−B, 2s).

These intervals are within the physical date range. In particular 12s≤x≤18s and B≤25s, so A≥1 and A≤7s+1. If B=x+hs≥W, then 20−ℓ−h≥2 in every row, giving D≥2s. Otherwise B=W, and the sum of the uncapped lower bounds is (35−ℓ)s+q−W≥25s−U. The caps in the two displayed minima are both at least 2s, and ceil((25s−U)/2)≤2s. Thus their maximum is at least ceil((25s−U)/2), as claimed.

## Replay and scope

The interval replay checked 1,530 supported assignments across eleven scales through s=1,000, covering the feasible permutations and sampled wrapping splits. A separate exhaustive exact matching replay checks all block orders and all possible anchor choices for s=1 through 4. As a comparison, an exhaustive search allowing four linear runs regardless of their first and last groups found minimum D=1,2,3 for s=1,2,3. That bounded observation makes no claim about four runs for general s. A ten-run order suffices for supported D=0 at every scale by lifting the existing interior unordered base schedule. [Hall-window replay](../../scripts/hall_exchange/check_circular_deadline_block_obstruction.js) · [Exhaustive circular-block replay](../../scripts/hall_exchange/check_circular_deadline_block_obstruction_small.js)

## Extension: the shortest class alone must be split

Even if the M and L classes may be interleaved arbitrarily, a circular-contiguous S group implies D>=s+ceil(r/2), where r=22s-U. If the last middle is S (including a wrap of the S group), then [1,W_S] gives D>=2s. Otherwise S is one linear block. Let x be its last middle and q the number of labels before that block. Every longer label before S has its third window ending by x+7s (there are 4s later S anchors), and every longer label after S has a first window starting at or after x-11s+1. Use the proof above with W=U, h=7, and ℓ=11; no regularity of the M/L words is needed. Its two lower bounds are min(24s+q-U,15s+q-x) and min(x+9s-B,2s), where B=max(U,x+7s). If B=x+7s the second gives 2s; otherwise the uncapped bounds sum to 24s+q-U. Both caps are at least 2s, yielding the asserted bound. In particular D<=1 requires splitting the shortest group for every s>=2.

There is a nearly matching upper. At base scale 1, the ordered-by-label middles (10,11,12,14,16,15,17,18,19,22) have a one-hole partial matching; replace the last middle by 21 to get a two-hole partial matching, all middles interior. In both the short group is strictly before the longer groups. Lift the first pattern in residues j<=s-r and the second in the remaining r phases. All middles are supported, since any coarse-22 date is at most U. The summed partial matching leaves s+r unmatched, retaining a single initial shortest block. Thus the lower and upper coincide for r=0 or 1. The script directly checks both calendars, 15,500 lifted triples (allowing holes), and the relevant Hall certificates. The small s=1 search over 91,924 assignments additionally found four linear runs are necessary for D=1 and eight for D=0; D=0 requires at least three circular shortest runs. No extrapolation of those last enumerations is claimed.
