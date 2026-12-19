# How many triangular chains are needed in the original coordinates?

Jiming Zhang · Reading note for [English version 4](v04/main.pdf)

**Two orders (p. 8, line 234).** The comparison is with the sum of the two separate ball bounds, \(2^{\lfloor n/2\rfloor}+2^{\lfloor(n-1)/2\rfloor}\). Assigning signs jointly improves that bound strictly for \(n\ge2\). For \(n=1\) both counts are two.

**Above saturation (p. 11, line 354).** For \(R>R_*\), choose a fixed code rate
\[
R_*<r<\min\{R,\log_2(4/3)\}.
\]
The lower inequality puts the comparison in the regime of vanishing unnormalized reverse divergence. The upper inequalities keep the number of orders within budget and make the rounding cost \(2^{nr+o(n)}=o((4/3)^n)\).

**Two witnesses (pp. 14–15 and 17, Lemma 7 and Theorem 9).** A block counts toward \(d\) if each formula has a satisfying assignment. The witnesses may differ even on shared input bits. For example, \(x\) and \(\neg x\) qualify. The selector activates the two sides on separate inputs.

**The local minimum (p. 17, line 511).** When the two formulas in a block are identical, reading the bits, then the gates in topological order, then \(X,Y\) attains the minimum for that block. One chain suffices if the formula is unsatisfiable. If it is satisfiable, two chains are necessary and suffice in this same order.
