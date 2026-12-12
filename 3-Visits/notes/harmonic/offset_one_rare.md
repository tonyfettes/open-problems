# Two groups with exact deadlines $2g,3g-1$ and one arbitrary deadline

**Theorem.** Let $g,e$ be positive integers. Suppose $a$ tasks have deadline $2g$, $b$ have deadline $3g-1$, and one additional task has deadline $e$. If
$$
 \frac{a}{2g}+\frac{b}{3g-1}+\frac1e\le1 ,
$$
then a 3-Visits schedule exists. Both $g,e$ and the two multiplicities are unbounded, and either ordinary group may be empty.

**At least six tasks in each group.** The density bound gives $g\ge5$. Put $D=6g-3a-2b$. Multiplying the density inequality by $6g$ yields
$$
 6g/e\le D-2b/(3g-1),
$$
so $D$ is a positive integer. Consider three cases.

* $D=1$. We have $e\ge6g/(1-2b/(3g-1))\ge6g+4b$. Schedule the ordinary tasks with two virtual clocks, then visit the exceptional task three times consecutively. Its first visit is on day $3(a+b)+1=6g+b$.
* $D=2$. We have $e\ge3g$. Temporarily assign the exceptional task to the long group. The new multiplicities satisfy $3a+2(b+1)=6g$. Use the [first five-column table](../two_three/two_three_frame.md), which visits six short and six long tasks three times each. Write the table in nine rows and insert $g-5$ columns after columns $3,3,2,2,1,1,0,0,0$ in the respective rows. Each first visit or return gap in the outer table was at most ten days for short tasks and fourteen for long tasks. These intervals cross at most two and three insertion points respectively. The resulting deadlines are $10+2(g-5)=2g$ and $14+3(g-5)=3g-1$.
* $D\ge3$. Use the same table, giving the exceptional task the unique short-task role completed on original days 1, 2, and 3. The first three slots precede the cut in row one, so these visits still fall on days 1, 2, and 3, sufficient for every positive integer $e$. The remaining roles use five short and six long tasks.

In the last two cases let $a',b'$ count the remaining tasks. Then $3a'+2b'\le6(g-5)$. Cycle through two short tasks or three long tasks per column. If the two incomplete groups must share the last column, precisely one short and one long task remain there. Alternate them. Without sharing, simply cycle in each remaining subcalendar until every task has three visits. In the embedding, each inner column's actual column index is nonincreasing across rows. For visits to a long task three rows apart, the cut moves at least one slot left, and its first visit is no later than the end of the insertion in row three. For visits fewer than three rows apart, a fixed inner column has gap at most $2g$. Thus long tasks in inner columns also meet $3g-1$. Remove empty slots for the full schedule. [Construction and day-by-day verification](../../scripts/calendars/check_offset_one_rare.py)

**A group with fewer than six tasks.** An empty group leaves two deadlines. For a singleton group apply [one common deadline and two exceptions](../common_deadline/two_exceptional_tasks.md). If the smaller group has 2 to 5 tasks, the [small-multiplicity proof](offset_rare_sparse_counts.md) reduces infinitely many inputs to 22 small calendars and 267 distinct finite inputs. Visit words were generated and checked task by task for every small calendar and finite input. For the finite inputs, the dates reserved for the majority class were also checked against exact window conditions. [Independent checker](../../scripts/calendars/check_offset_rare_sparse.py)
