# Version archive

[Current manuscripts](README.md)

These records preserve the earlier texts and their corrections. Dates refer to Git commits. The original files remain at their existing paths.

## Sparse arity, English v02

[First commit at this path, 2026-12-19](https://github.com/ypp6rc46vr-commits/triangular-decomposition-ordering/commit/4ae22d1ecee10dd1a17e91c5db4991e0e3079249) · [PDF at that commit](https://github.com/ypp6rc46vr-commits/triangular-decomposition-ordering/blob/4ae22d1ecee10dd1a17e91c5db4991e0e3079249/papers/sparse-arity/en/main.pdf) · [Source](https://github.com/ypp6rc46vr-commits/triangular-decomposition-ordering/blob/4ae22d1ecee10dd1a17e91c5db4991e0e3079249/papers/sparse-arity/en/main.tex)

The [revised English preprint](papers/sparse-arity/en/v04/main.pdf) and [Chinese translation](papers/sparse-arity/zh/main.pdf) incorporate the clarifications below. See the [revision notes](papers/sparse-arity/NOTES_v04.md).

**Clarifications to the English preprint, version 2** ([source](papers/sparse-arity/en/main.tex)):

- Line 129: for each **fixed feasible prefix**, count the possible next values. The bound does not compare the numbers of distinct values of two coordinates over the entire solution set.
- Line 184: take one generating word for each of $K+1$ distinct offsets. Different words need not give different offsets.
- Line 349: the four residual values are candidates. A given prefix may permit fewer.
- Line 355: at every step restrict the **current** formula with all previous choices already substituted. Testing each variable against the original formula independently would not preserve satisfiability.
- Lines 355 and 359: use fresh random bits for each call. If a call times out or does not return a permutation, count it as a vote for a fixed side, even on a promised input. This rule does not require testing the promise.

## Fill budgets, English v02

[First commit at this path, 2026-12-19](https://github.com/ypp6rc46vr-commits/triangular-decomposition-ordering/commit/2ef4e44fc527254437f3241fb755baa5be2293ea) · [PDF at that commit](https://github.com/ypp6rc46vr-commits/triangular-decomposition-ordering/blob/2ef4e44fc527254437f3241fb755baa5be2293ea/papers/fill-budgets/en/main.pdf) · [Source](https://github.com/ypp6rc46vr-commits/triangular-decomposition-ordering/blob/2ef4e44fc527254437f3241fb755baa5be2293ea/papers/fill-budgets/en/main.tex)

[Version 6](papers/fill-budgets/v06/) extends the reduced-basis estimate to both systems. Theorem 10 distinguishes three growth rates among zero-fill orders of the unshifted system. [Version history](papers/fill-budgets/v06/NOTES.md) · [Original archive](papers/fill-budgets/)

**Corrections to the English preprint, version 2** ([source](papers/fill-budgets/en/main.tex)):

- Line 28: the surviving monomials are counted separately in each **record equation**, not in every basis polynomial. A coordinate is a record when its index exceeds all earlier indices. Counting just these equations suffices for the lower bound on the entire reduced basis.
- Line 172: at most two terminal squares need reduction. When $k=L\ge 2$, the leading power of the second terminal variable has degree $2^L$, so its square is already standard. The upper bound uses only "at most two".
- Line 324: to recognize the stated family among arbitrary expanded inputs, reject a zero scalar and verify the entire polynomial identity, including the absence of terms of degree above two. Checking only coefficients through degree two would also accept $x^3+x^2-3x+2$. Every input variable must occur as the output of exactly one equation: distinct outputs alone would let the single equation $Q(v-u)=0$ pass even though $u$ is unconstrained. The priority-queue bound counts index operations after coefficient checks.

These corrections do not change the original numbered results. The revised edition incorporates them.
