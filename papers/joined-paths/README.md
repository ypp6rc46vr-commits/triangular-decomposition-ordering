# How much fill preserves the size of a reduced lexicographic basis on two joined paths?

Jiming Zhang · English and Chinese preprints, version 2 · [PDF](en/main.pdf) · [LaTeX](en/main.tex) · [English clarifications](en/CLARIFICATIONS_v02_CONSOLIDATED.md) · [中文译稿](zh/main.pdf) · [中文源码](zh/main.tex) · [中文阅读补注](zh/READING_NOTE_v02.md) · [Checksums](SHA256SUMS)

**Read the English text with the clarifications.** In the one-path case, the product bound after X concerns the first path; the first record on the second path has its own factor. On page 6 compare monomials in the high variables only. The Chinese note identifies the two local window tests.

For two binary paths of length L with a quadratic join, count how many paths appear before the join variable in increasing variable order. For counts 0, 1 and 2, the sizes in expanded terms are on the scales N³, LN² and LN respectively, where N = 2^L. These scales hold uniformly up to constant factors exactly for bounded fill budgets. Their exponential rates persist exactly for sublinear budgets. The results concern reduced lexicographic bases in the original variables, not runtime.

**Scope of Lemma 5.** As in the paragraph before (2), take b = o(L), L sufficiently large along that sequence and f(π) ≤ b. The degree and sign conclusions are not assertions for every finite L.

## Verification

Two modules supply 18 local checks, including a coefficient identity, index inequalities, window tests, a node-count bound and conditional iterations of moment estimates. Standard monomials, interpolation, analytic estimates and the uniform classification are supported by written proofs, not a complete Lean formalization.

The [source tree](lean/) and [ZIP](lean-source.zip) use Lean 4.24.0 and a pinned mathlib revision. See the [clean build](clean-build.log) and [declaration types and axioms](audit.log). Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscript. AI-assisted internal checks are not external peer review.

Compile each standalone source three times: pdfLaTeX in `en/`, XeLaTeX in `zh/`. From this directory, with elan installed:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The [MIT license](lean/LICENSE) covers only the original Lean code, not the paper or third-party dependencies.
