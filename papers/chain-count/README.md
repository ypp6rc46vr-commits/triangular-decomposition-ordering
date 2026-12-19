# How many triangular chains are needed in the original coordinates?

Jiming Zhang · English preprint, version 4 · [PDF](en/v04/main.pdf) · [LaTeX](en/v04/main.tex) · [Reading note](en/READING_NOTE_v04.md) · [Proof clarifications, pp. 9 and 11](en/CLARIFICATIONS_v04.md) · [Checksums](SHA256SUMS)

中文译稿 v02 · [PDF](zh/v02/main.pdf) · [LaTeX](zh/v02/main.tex) · [第 5 页阅读说明](zh/READING_NOTE_v02.md)。第 148 行“二次幂”指二的整数次幂。

For a finite rational point set, the branches must be monic triangular chains in the original coordinates. Their ideals must intersect to give the vanishing ideal. A branch fixes its own order before reading any values. Different branches may overlap.

For the matching example with n four-point blocks, when up to two orders may be chosen, the minimum is 2^s for n = 2s and ⌈4·2^s/3⌉ for n = 2s + 1. The lower bound applies to any pair, but equality need not hold for an arbitrary prescribed pair. See the [note](en/READING_NOTE_v04.md) for the endpoint, rate and satisfiability conventions. The paper also treats growing order budgets and the difficulty of combining chains on a circuit family.

## Verification

The [source tree](lean/) and [archive](lean-source.zip) are a separate Lean 4.24.0 project with pinned mathlib. The [clean build](clean-build.log) and [audit](audit.log) cover 51 local declarations across seven modules. They include product weights for branching profiles, finite tables, parts of the two-chain construction, central-layer inequalities, a matching implication and binomial identities.

The ideal correspondence, full two-order formula, covering and entropy arguments, asymptotics and complexity reductions are paper proofs. The audit does not certify them end to end. AI-assisted internal checks are not external peer review. Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscript.

Compile the standalone source three times with pdfLaTeX inside `en/v04/`. For the Chinese translation, run XeLaTeX three times in `zh/v02/`. To check the distribution and replay the formal parts, run from this directory with elan installed:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The [MIT license](lean/LICENSE) covers only the original Lean code, not the paper or third-party dependencies.
