# Three free columns and four long tasks

**Theorem.** Let $d\ge3$ and $f\ge d$. Suppose $d-3$ tasks have deadline $d$, four tasks have deadline $f$, and one task $X$ has any positive integer deadline $e$. If the density is at most one, there is a three-visit schedule.

The density inequality reduces to
$$
 3f>4d,\qquad e\ge\frac{df}{3f-4d}.
$$
For $2f<3d$, this implies $e-3d\ge4d(3d-2f)/(3f-4d)>8$. Use the [two-period schedule](../fixed_count/upper_deadline.md) for the $d+1$ ordinary tasks and visit $X$ on the three following days. Its first visit is on day $3d+4$.

For $f=2d$, density gives $e\ge d$, so $X$ can join the short tasks in a two-period schedule. For $f>2d$, leave columns $1,2,3$ free. Give the other $d-3$ columns to the short tasks for three rows. In the free columns write
$$
    XXX\quad/\quad BCD\quad/\quad FBC,
$$
and then append $DFBCDF$. Here $B,C,D,F$ are the four long tasks. The last of them first appears on day $2d+1$, and all return gaps are at most $2d+1$.

## A moving exceptional visit near the ratio two

Suppose $f=2d-a<2d$ and $4a+1\le d$. Density gives
$$
 e\ge d+\frac{2da}{2d-3a}>d+a .
$$
Leave columns $a+1,2a+1,3a+1$ free. In three successive rows fill them with $XBC$, $DXF$, $BCX$ and append $DFBCDF$. The successive gaps for $X$ are $d+a$, and those first two long tasks return exactly $2d-a$ days after their first visits. The last long first visit is at $d+3a+1\le2d-a$. The first return gaps for $D,F$ are $2d-a$ and $2d+1-3a$. All later long gaps are at most $\max(4,d+3-2a,d+2-a)\le f$.

## Two small calendars for the other ratios

Now assume $d\ge6$. If $3d/2\le f\le5d/3$, density implies $e\ge5d/3$. If $5d/3\le f\le7d/4$, then $e\ge7d/5$. The following width-six calendars suffice in those two ranges. Labels $0,1,2$ have deadline 6, labels $3,4,5,6$ have the tabulated deadline $F$, and label 7 has deadline $E$.

| $F$ | $E$ | Visits in chronological order |
| ---: | ---: | --- |
| 9 | 10 | `000512364712513264775364` |
| 10 | 7 | `111420735620473620547563` |

To embed a calendar of width $H$ in width $d\ge H$, put each old event of day $t$ on day $\lceil td/H\rceil$. Its first visits and gaps increase to at most $\lceil dD/H\rceil$ for an old deadline $D$. Old short tasks therefore meet $d$. Every old date falls in one of the $H$ columns $\lceil cd/H\rceil$ with $1\le c\le H$, since translation by $H$ translates the image by $d$. In each of the $d-H$ complementary columns put one additional short task in the first three rows. Delete any unused days. This supplies the required $d-3$ short tasks and meets the long and exceptional deadlines in both ranges. When $7d/4<f<2d$, the preceding moving-column construction applies because $4(2d-f)<d$.

For $d=3$ there are only two deadlines. For $d=4$ the four long tasks share a deadline and there are only [two other tasks](two_exceptional_tasks.md). For $d=5$ the only case left by the direct constructions is $f=8$, with $e\ge10$. The schedule `112301546023045463265` uses labels $0,1$ of deadline 5, $2,3,4,5$ of deadline 8 and label 6 of deadline 9. The [constructor](../../scripts/calendars/check_four_long_tasks.py) independently checks every seed and replays 13,491 profiles at their smallest admissible integer $e$.
