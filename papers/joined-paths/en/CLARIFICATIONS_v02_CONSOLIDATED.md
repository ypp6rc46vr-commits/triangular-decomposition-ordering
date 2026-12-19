# Consolidated clarifications to the English paper, version 02

*How much fill preserves the size of a reduced lexicographic basis on two joined paths?*  
Jiming Zhang

**Page 5, Exactly one path before the join, source line 143.** The product bound after $X=x_{1,m}$ applies to the **first path only**. Put $B=2^b$. Each record bound counts possible values at a fixed preceding prefix. The three factors in the tail count are as follows.

| Records | Bound |
|---|---|
| First path, after $X$ | Product at most $2^{L-m}\le B$ |
| Second path, first record | At most $2B$ choices given the translated join $y-2^{L-m}X$ |
| Second path, after its first record | Product at most $B$ |

An empty product is one. For example, take $b=0$, read the first path in increasing index order, then $y$, then the second path in decreasing index order. Here $X=z$ and $B=1$. For an interior value of $u=y-z$ the two possibilities $T_0=u-1$ and $T_0=u-2$ are both available. This is why the first record on the second path needs its own factor.

Projection omits the determined nonrecord variables. On the retained variables the triangular translation preserves leading monomials, so the product description counts the minimal generators of the projected initial ideal exactly. For the tail block, fixing every exponent except the join exponent leaves at most one minimal generator. The bound on the number of exponent choices is at most $(B\cdot 2B\cdot B)^2=4B^6$, using $d+1\le d^2$ for each record bound $d\ge2$. Count the old records through $X$ separately from the tail, and add one linear leading monomial for each omitted variable. Together these add $O(L)$ generators to the tail count. The resulting upper bound in (2) is $O((L+B^6)N^2)$.

**Page 6, Coordinates and fibers, source lines 166–176.** In the coefficient extraction step, compare monomials in the high variables $(V,Z)$ only. Group the global normal form as $\sum_H P_H(u)H(V,Z)$. The largest $H$ with $P_H\ne0$ equals the largest high monomial $M$ occurring in any fiber normal form. Indeed, a larger maximal $H$ would have $\deg P_H<|J_H|$ and $P_H$ would vanish at all $|J_H|$ corresponding nodes. Conversely, smaller high monomials cannot produce $M$ by reduction on a fiber where $M$ occurs. The coefficient $P_M(u)$ therefore interpolates the local coefficients on $J_M$. It may have positive degree. Individual terms in the full set of variables have the form $u^a H$.

**Page 8, proof of Lemma 4, source line 247.** Compare logarithms of the absolute values of the weight denominators. The distinct nodes have spacing **at least one**, since their differences are nonzero integers. For $R=1<S$ the nodes before translation are the consecutive multiples $qS$ with $1\le q<N/S$, so their spacing is $S$. The lower bound of one and the diameter bound $O(N)$ suffice for the first $O(B)$ factors on each side. The logarithmic comparison remains $O(B\log N)$.

**Page 9, Lemma 5, source line 287.** The lemma uses the regime specified before (2). For the case of one path represented before the join, along any sequence $b=o(L)$ the claim holds for all sufficiently large $L$ and all orders with $f(\pi)\le b$.

**Page 11, Verification and disclosure, source line 329.** The two local window tests are `Growing126.wide` and `Growing126.narrow`. The first identifies the endpoints of the integer interval before clipping in (5). The second tests whether two consecutive integers satisfy the local inequalities in the narrow case, using the remainder decomposition and $A\mid S$. The separate statement `Growing126.full` checks when all the specified windows fit within the index range. These local checks leave the interpolation, analytic estimates and uniform classification to the paper proofs.

These clarifications leave the estimates and the two budget thresholds in Theorem 1 unchanged.
