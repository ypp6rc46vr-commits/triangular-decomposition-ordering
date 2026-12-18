# What coefficient signs reveal about variable order in triangular representations

Jiming Zhang · Scope of English version 6

## What the peaks measure

The variables are read in the original coordinates, one coordinate per layer. A layer is charged the sum of the main degrees of its equations and, separately, the sum of their term counts after expansion and collection. Each peak is the maximum of the corresponding sums over layers. A joint budget requires the same representation to meet both bounds. The estimates concern explicit polynomial output. They give no running-time guarantee for a solver.

## The ring and Theorem 4

Sections 4 and 5 assume exactly one break. Theorem 4 uses precisely the boundary edges and diagonals of a polygon triangulation. The read order reverses an elimination order, so the earlier neighbors of each vertex form a clique. The linear scan assumes that the edges and triangle incidences are supplied.

In the proof of Theorem 4, the increment is the number of **new bits at one coordinate**. For the initial blocks $r,r+1$, read as $u_r,v_r,u_{r+1},v_{r+1}$, the four increments are

$$
D(r),\quad H(r)-D(r),\quad J(r,r+1),\quad H(r+1)-D(r+1).
$$

The first is at most $h_T$ and each of the other three is at most one. In the fan centered at block one, the first two coordinates reveal three bits and one further bit, respectively. The first block reveals four bits in total, while its largest increment is three. The two fan optima $8$ and $2^{m-1}$ coincide at $m=4$ and differ for $m\ge5$.

## The dense family

The probability statements use a uniform common permutation of columns with equation order fixed. A rule ignoring signs returns a single order. The sign-based recovery algorithm also allows reordered equations. Its linear term bound uses the small difference sets specified in Section 6.1.

- For the general cover model, the degree-only success probability is $\exp(-\Theta_A(n))$ at budget $n^A$ for fixed $A>0$. The same estimate holds for the term peak alone or both peaks together for fixed $A>1$.
- With squarefree monic rational chains, all branches use the same order and every root at a branch prefix must extend to a final point. For fixed $A>1$, charging every occurrence gives $\exp(\Theta_A((\log n)^2))$ successful orders out of $n!$ for the joint budget, even with full reduction. With sharing the fraction is $\exp(-\Theta_A(n))$ when each distinct equation is charged once per layer, the chain list is free and full reduction is optional. The construction may list exponentially many chains.
- Section 8 gives a term peak of at least $\lceil(n-1)/4\rceil$ for every order, including with sharing. Every actual extension must have a certificate whose specialization is a nonzero polynomial. For any term budget $o(n)$ the success fraction is eventually zero. At the exact budget $n$, the paper gives an exponential upper bound on the fraction but no matching lower estimate for the term or joint budget.

## Verification

Lean checks cover selected steps. For the last bound, they include constructing solutions, selecting a residue class and proving the inequality from a supplied decomposition of the covering polynomials into univariate parts and terms with a selected earlier variable. Relabeling the columns, obtaining this decomposition from the expanded equations and passing to the asymptotic statement use the written proof. The formal checks do not establish the entire paper.
