# Clarification to the proof of Lemma 8

Jiming Zhang · *What coefficient signs reveal about variable order in triangular representations* · English version 6, page 11, source line 320

In the last sentence of the proof, “the largest changed coefficient” means **the largest absolute value of a coefficient among positions where the two binary assignments differ**.

Indeed, let $J$ be the nonempty set of those positions and let $a_l$ be the coefficient of $z_l$ in (9). Choose $j\in J$ maximizing $|a_j|$. In either case of the proof the selected magnitudes grow by a factor of at least four. Hence

$$
\sum_{l\in J\setminus\{j\}} |a_l|
\le |a_j|\sum_{r=1}^{\infty}4^{-r}
= |a_j|/3 < |a_j|.
$$

Each changed bit contributes a difference of $1$ or $-1$. The term at $j$ therefore cannot be canceled by the others, so the two assignments give distinct values of the next coordinate. The statement of Lemma 8 and its consequences are unchanged.
