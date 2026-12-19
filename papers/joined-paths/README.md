# How much fill preserves the size of a reduced lexicographic basis on two joined paths?

Jiming Zhang · English preprint, version 2 · [PDF](en/main.pdf) · [LaTeX](en/main.tex) · [Checksums](SHA256SUMS)

For two binary paths of length L with a quadratic join, count how many paths appear before the join variable in increasing variable order. For counts 0, 1 and 2, the sizes in expanded terms are on the scales N³, LN² and LN respectively, where N = 2^L. These scales hold uniformly up to constant factors exactly for bounded fill budgets. Their exponential rates persist exactly for sublinear budgets. The results concern reduced lexicographic bases in the original variables, not runtime.

**Scope of Lemma 5.** As in the paragraph before (2), take b = o(L), L sufficiently large along that sequence and f(π) ≤ b. The degree and sign conclusions are not assertions for every finite L.

## Verification

Two modules supply 18 local checks, including a coefficient identity, index inequalities, window tests, a node-count bound and conditional iterations of moment estimates. Standard monomials, interpolation, analytic estimates and the uniform classification are supported by written proofs, not a complete Lean formalization.

The [source tree](lean/) and [ZIP](lean-source.zip) use Lean 4.24.0 and a pinned mathlib revision. See the [clean build](clean-build.log) and [declaration types and axioms](audit.log). Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscript. AI-assisted internal checks are not external peer review.

Compile the standalone source three times with pdfLaTeX in `en/`. From this directory, with elan installed:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The [MIT license](lean/LICENSE) covers only the original Lean code, not the paper or third-party dependencies.
