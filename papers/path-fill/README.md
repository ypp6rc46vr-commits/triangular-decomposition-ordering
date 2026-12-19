# Where to spend a fill budget on a path for a reduced lexicographic basis

Jiming Zhang · English preprint, version 2 · [PDF](en/main.pdf) · [LaTeX](en/main.tex) · [Checksums](SHA256SUMS)

For the binary recurrence path, Theorem 1 determines the leading saving from n² terms for positive integer fill budgets b = o(n). Theorem 2 treats zero fill separately. Theorem 3 estimates the term count for a supplied order on a broader class of paths. Its selection guarantee compares only the orders in an explicit list, without enumerating all permutations or writing the basis.

## Verification

Three modules provide 14 local checks of recurrence monotonicity, conditional estimates, rounding error propagation, a selection inequality and algebraic identities. The interpolation, correspondence between reductions and paths, actual rounding algorithm, bit complexity and asymptotics remain paper proofs.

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
