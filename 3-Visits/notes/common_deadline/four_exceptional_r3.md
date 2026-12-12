# Four exceptional tasks and three free columns

Let $D-3$ tasks have deadline $D$ and four further tasks $A,B,C,E$
have positive integer deadlines $a\le b\le c\le e$. Every such instance
of density at most one admits a three-visit schedule.

There are $D+1$ tasks. If $b\ge D$, the [second-smallest-deadline
theorem](../fixed_count/second_minimum.md) applies. If $e\ge3D+1$, first schedule the
other $D$ tasks by the [three-exception theorem](three_exceptional_tasks.md). Then visit $E$ on days
$3D+1,3D+2,3D+3$. It remains to treat $b<D$ and $e\le3D$.
Density says
$$
                 1/a+1/b+1/c+1/e\le3/D .
$$
Since $b<D$ and $c,e\le3D$, this implies $a>3D/4$. Since $a,b<D$
and $e\le3D$, it also implies $c>3D/2$.

Set $s=a+b<2D$. By $1/a+1/b\ge4/s$ and $c\le e$,
$$
   4/s+2/e\le3/D,\qquad
   s+e-4D\ \ge\ \frac{(s-2D)(3s-8D)}{3s-4D}>0 .
$$
The denominator is positive by the first inequality. The three bounds
for the first appearances below are therefore
$$
      a+2b\ge2D+1,\qquad a+b+c\ge3D+1,\qquad a+b+e\ge4D+1 .
$$
The first uses $a,b>3D/4$, the second additionally uses $c>3D/2$.
All three use integrality.

Leave the following three columns free in three rows of length $D$:
$$
                     1,\qquad q=1+D-a,\qquad z=1+2D-a-b .
$$
Indeed $1<q<z\le b<D$. Give one common task each remaining column,
visiting in all three rows. The free positions and the three days
immediately afterwards are filled by the following table.

| Calendar position | First free date | Second free date | Third free date |
| --- | --- | --- | --- |
| Row 1 | $A$ | $A$ | $B$ |
| Row 2 | $A$ | $B$ | $C$ |
| Row 3 | $B$ | $C$ | $E$ |
| Days $3D+1,3D+2,3D+3$ | $C$ | $E$ | $E$ |

The first dates of $B,C,E$ are $z,D+z,2D+z$; the three integer
inequalities give the respective bounds $b,c,e$. The gaps of $A$ are
$D-a,a$, those of $B$ and $C$ are $b,a$, and those of $E$ are
$D+2-z,1$. They meet their deadlines since $a>D/2$, $b\le c$,
$z\ge3$, and $e>D$.
The [checker](../../scripts/calendars/check_four_exceptional_r3.py) constructs the original
calendar and checks the individual visit dates.
