# A stronger bound on cells covered three or more times

Any cover of the board by at most fourteen all-zero rectangles has **two distinct cells covered at least three times, or a cell covered at least four times**. This conclusion has no area hypothesis. Repeated rectangles count as separate positions.

Let $X_{pq}$ count the rectangles through $(p,q)$, let $A$ be the sum of their areas, and put $F=\sum_{pq}\binom{\max(X_{pq}-1,0)}2$. A triple hit contributes one to $F$, a fourfold hit contributes three, and a fivefold hit contributes six. If every cell has multiplicity at most three, $F$ counts the triply covered cells. For the four possible area budgets arising from Checkpoint 142’s maximum-count reduction, the new bounds are as follows.

| Maximum possible area | 392 | 400 | 408 | 416 |
| --- | ---: | ---: | ---: | ---: |
| Earlier lower bound on $F$ | 6 | 4 | 3 | 1 |
| New lower bound on $F$ | 7 | 5 | 4 | 3 |

Write $M$ for the matrix indicating the 336 zeros. Define $G=39M-29J$, where $J$ is the all-ones matrix. The columns of $G$ have Gram matrix $6084 I-279J$. Let $Z=XG^T$ and $d_p=\sum_q X_{pq}$. Legality and coverage give

$$\operatorname{tr} Z=10A,\qquad \|Z\|_F^2=6084(3A-672+2F)-279\sum_p d_p^2.$$

Each rectangle contributes a matrix of rank at most one. All columns of $Z$ lie in the span of the selected row indicators. Its orthogonal complement has dimension at least seven. Projecting the columns of $Z-aI$ onto that complement gives $\|Z-aI\|_F^2\ge7a^2$. Every integer $d_p$ satisfies $(d_p-b)(d_p-b-1)\ge0$ for every integer $b$. Combining the bounds yields

$$20aA\le 6084(3A-672+2F)-279\big((2b+1)A-21b(b+1)\big)+14a^2.$$

Choosing $a=1251/4$ and $b=21$ cancels $A$ and gives $F>1$. Integrality then gives $F\ge2$. The pairs $(a,b)=(280,18)$ and $(291,19)$ give the bounds in the table via

$$987070\le2329 A+12168F,\qquad676494\le1551 A+12168F.$$

The universal argument and constants are checked in Lean. [Shifted trace proof](src/ShiftedTrace.lean) · [Earlier overlap theory](../checkpoint-142/src/ShapeConcentration.lean)
