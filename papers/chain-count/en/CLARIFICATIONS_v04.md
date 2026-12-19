# Two clarifications to the proof for two orders and the rate comparison

Jiming Zhang · English version 4 of *How many triangular chains are needed in the original coordinates?* · Page numbers refer to the PDF and line numbers to the TeX source.

**Conditioning on mismatches (p. 9, lines 289–300).** Count $t$ mismatches with the branch center across **all** $\ell$ positions where the centers differ. Of those $\ell$ positions, $j$ belong to $J$. Conditional on $t$, the mismatches form a uniform $t$-subset. The probability that it includes all $j$ specified positions is $\binom{t}{j}/\binom{\ell}{j}$. Multiplication by $2^{j-t}$ gives the displayed factor, zero for $j>t$.

**Information density and random codebooks (p. 11, lines 342–344).** For **one use** of the binary symmetric channel with crossover probability $1/3$ and uniform input, the information density takes two values one bit apart. Its mean is $R_*$ bits and its variance is $2/9$ squared bits. For $n$ independent uses, the information density is the sum of the individual densities, with $n+1$ possible values, mean $nR_*$ and variance $2n/9$. In the comparison with Yagli and Cuff, Theorem 1, draw each codeword independently from the uniform product distribution on $\{0,1\}^n$. Independence alone does not suffice. The comparison concerns expected output error in the one-norm. The pointwise covering guarantee uses the separate truncation argument below it.

The formulas and numbered conclusions are unchanged.
