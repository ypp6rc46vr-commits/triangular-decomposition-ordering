# Variable ordering in triangular decomposition

Can a hard instance be made easier by changing the order of its original variables? This repository separates a poor order from a cost that **every** order incurs. The costs concern explicit triangular representations, not elapsed time inside a particular computer algebra system.

## Current manuscripts

- **Peak degrees of rational triangular chains and Landau's function** · [English PDF](papers/landau-peaks/en/main.pdf) · [LaTeX](papers/landau-peaks/en/main.tex) · [中文译稿](papers/landau-peaks/zh/main.pdf) · [中文源码](papers/landau-peaks/zh/main.tex) · [Reading notes](papers/landau-peaks/READING_NOTE_v02.md) · [Proof scope](papers/landau-peaks/) · [Lean ZIP](papers/landau-peaks/lean-source.zip)
- **How much fill preserves the size of a reduced lexicographic basis on two joined paths?** · [English PDF](papers/joined-paths/en/main.pdf) · [LaTeX](papers/joined-paths/en/main.tex) · [English clarifications](papers/joined-paths/en/CLARIFICATIONS_v02_CONSOLIDATED.md) · [中文译稿](papers/joined-paths/zh/main.pdf) · [中文源码](papers/joined-paths/zh/main.tex) · [中文阅读补注](papers/joined-paths/zh/READING_NOTE_v02.md) · [Proof scope](papers/joined-paths/) · [Lean ZIP](papers/joined-paths/lean-source.zip)
- **Where to spend a fill budget on a path for a reduced lexicographic basis** · [English PDF](papers/path-fill/en/main.pdf) · [LaTeX](papers/path-fill/en/main.tex) · [中文译稿](papers/path-fill/zh/main.pdf) · [中文源码](papers/path-fill/zh/main.tex) · [Proof scope](papers/path-fill/) · [Lean ZIP](papers/path-fill/lean-source.zip)
- **How many triangular chains are needed in the original coordinates?** · [English PDF](papers/chain-count/en/v04/main.pdf) · [LaTeX](papers/chain-count/en/v04/main.tex) · [Reading note](papers/chain-count/en/READING_NOTE_v04.md) · [Proof clarifications](papers/chain-count/en/CLARIFICATIONS_v04.md) · [中文译稿](papers/chain-count/zh/v02/main.pdf) · [中文源码](papers/chain-count/zh/v02/main.tex) · [中文阅读说明](papers/chain-count/zh/READING_NOTE_v02.md) · [Proof scope](papers/chain-count/) · [Lean ZIP](papers/chain-count/lean-source.zip)
- **Optimal variable orders for triangular representations of finite point sets** · [English PDF](papers/reachability/en/main.pdf) · [LaTeX](papers/reachability/en/main.tex) · [中文译稿](papers/reachability/zh/main.pdf) · [中文源码](papers/reachability/zh/main.tex)
- **Fill budgets and the size of triangular and lexicographic representations** · [English PDF](papers/fill-budgets/v06/en/main.pdf) · [LaTeX](papers/fill-budgets/v06/en/main.tex) · [中文译稿](papers/fill-budgets/v06/zh/main.pdf) · [中文源码](papers/fill-budgets/v06/zh/main.tex) · [Lemma 3 / 引理 3](papers/fill-budgets/v06/SCOPE_v06_zh_v05.md) · [Proofs](papers/fill-budgets/v06/) · [Lean ZIP](papers/fill-budgets/v06/lean-source.zip)
- **Triangular equations for affine cubes: degree thresholds, rational descent and the cost of finding an order** · [English PDF](papers/affine-cubes/en/main.pdf) · [LaTeX](papers/affine-cubes/en/main.tex) · [中文译稿](papers/affine-cubes/zh/main.pdf) · [中文源码](papers/affine-cubes/zh/main.tex) · [Scope and quantifiers](papers/affine-cubes/SCOPE.md) · [Clarifications](papers/affine-cubes/SCOPE_ADDENDUM_v05.md) · [Proofs](papers/affine-cubes/) · [Lean ZIP](papers/affine-cubes/lean-source.zip)
- **Choosing a triangular order with at most three variables per equation** · [English PDF v04](papers/sparse-arity/en/v04/main.pdf) · [LaTeX](papers/sparse-arity/en/v04/main.tex) · [中文译稿](papers/sparse-arity/zh/main.pdf) · [中文源码](papers/sparse-arity/zh/main.tex) · [Scope](papers/sparse-arity/SCOPE_v04_zh_v03.md) · [Proofs](papers/sparse-arity/) · [Lean ZIP](papers/sparse-arity/lean-source.zip)
- **What coefficient signs reveal about variable order in triangular representations** · [English PDF](papers/coefficient-signs/en/main.pdf) · [LaTeX](papers/coefficient-signs/en/main.tex) · [中文译稿](papers/coefficient-signs/zh/main.pdf) · [中文源码](papers/coefficient-signs/zh/main.tex) · [Lemma 8 clarification](papers/coefficient-signs/CLARIFICATION_v06.md) · [Scope and examples](papers/coefficient-signs/SCOPE.md) · [Proofs](papers/coefficient-signs/) · [Lean ZIP](papers/coefficient-signs/lean-source.zip)

[Version archive](ARCHIVE.md)

These are research preprints, not peer-reviewed publications. See the [proof index and limitations](LEAN.md). Compile each standalone source three times in its own directory with pdfLaTeX (English) or XeLaTeX (Chinese).

## Counting chains

How much does it cost to require branches to share an order? In the four-point block family, allowing two carefully chosen orders instead of one changes the exponential growth rate of the minimum number of chains. The [paper](papers/chain-count/) counts explicit chains whose ideals intersect to give the input ideal. It allows overlap and does not count expanded coefficient size.

## Spending fill on one path

With one extra edge, where should an order depart from sequential reading? On the [binary path](papers/path-fill/), the best leading saving in reduced lexicographic basis size requires skipping one position after about √(2n) unit steps. This counts expanded terms, not solver time.

## Fill on two joined paths

The [two joined paths paper](papers/joined-paths/) classifies the size of the reduced lexicographic basis for every order within a fill budget. Even the same added edge and width can give exponentially different term counts.

## Sparse arity

For the affine cubes in this paper, two variables per equation allow a polynomial-time ordering algorithm. With three, deciding whether a suitable order exists is coNP-complete for each fixed budget of at least four. See the [scope and conventions](papers/sparse-arity/SCOPE_v04_zh_v03.md).

## Fill budgets

Theorem 10 distinguishes three growth rates among zero-fill orders of the unshifted system.

For two families of sparse quadratics, allowing one more fill edge halves the best peak degree until the peak reaches two. An order of elimination width two attains the bounds. The [paper](papers/fill-budgets/v06/) compares triangular representations, lexicographic bases and reduced bases. Its separate Lean package checks selected steps, not the full optimization theorems.

## Reachability: verified results

- **Cycles.** `Cycle119.A`, `B` and `C` give a family with $2^n$ solutions distinguished by each original coordinate. In the stated univariate cover model the sum of degrees is at least $2^n$ even when different records choose different coordinates. Suitable rational chains attain the bounds.
- **Paths.** Breaking the cycle changes the picture. `Path119.P1`, `P2`, `exact_chain` and `cost_exact` connect prefix fibers, degree lower bounds and a realizing chain. The peak can range from 2 to $2^n$ depending on the order (`C_min`, `C_max`).
- **Functional graphs.** `Fn119.Graph.F2`, `Fn119.concrete` and `FnOpt119.F3_graph` address certified systems and their order-dependent costs. They are not claims for arbitrary polynomial systems.
- **Finite point tables.** `Orbit119.minimax`, `coverPeak` and `exactChain` relate a minimax fiber width to the stated model over the same field. `bestRat` and `bestComplex` illustrate why a restriction on the coefficient field matters.

The chain order in the formalization reads from low to high; an elimination order may use the reverse convention. We do not assert a lower bound for arbitrary compressed representations, a runtime improvement, or a proof about the internals of Maple.

## Reachability: formal proof archive

Jiming Zhang · Lean 4.24.0 · [Source archive](lean-source.zip) · [Checked theorem signatures](audit.log)

The [browsable source tree](lean/) and the ZIP contain a pinned mathlib revision, the local source modules and their checksums. With Lean installed via elan, run from a clean checkout:

```sh
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The audit lists the exact hypotheses and axiom dependencies of 29 selected declarations. This does not certify additional claims outside those statements.

Archive SHA-256: `27ae8718a44bb110825a6eb4a27ea71dc3906d8c5a2d5788b8f256998d62e196`

The original Lean code is MIT-licensed (see `lean/LICENSE`). This does not license papers or third-party dependencies. AI tools assisted with proofs, Lean code and writing.
