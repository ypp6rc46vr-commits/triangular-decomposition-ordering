# Version 4 of *Choosing a triangular order with at most three variables per equation*

The theorem statements retain the complexity bounds of version 2. The cost is the minimum peak sum of main degrees over exact triangular representations in the original coordinates. It measures representation size in this sense alone.

Version 3 clarified the traversal of a path, the use of distinct offsets, the upper bound of four candidate residuals and the substitution of all earlier choices in the current formula. Version 4 specifies two points in the proofs.

* In Theorem 4 the bound on later cycle coordinates counts possible next values **for each fixed realized prefix**. The total number of values of a later coordinate can exceed that of the starting coordinate.
* In Theorem 10 every call has a time limit. A timeout or malformed output votes for the zero restriction, even on a promised instance. Independent calls at one step use the same pair of restrictions and fresh randomness. No test of the promise or cost is needed.

The two groups in Lemma 11 include the local nonordinary coordinates off their respective cycles. In Theorem 12 each branch permutation is fixed in advance across all link readings. The decision-tree measure is maximum node outdegree. The Lean checks cover local statements only.
