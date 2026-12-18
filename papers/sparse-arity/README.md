# Choosing a triangular order with at most three variables per equation

Jiming Zhang · Research preprint · [English PDF v04](en/v04/main.pdf) · [LaTeX](en/v04/main.tex) · [中文译稿 v03](zh/main.pdf) · [中文源码](zh/main.tex)

[Scope and proof conventions / 范围说明](SCOPE_v04_zh_v03.md) · [Revision notes](NOTES_v04.md) · Earlier English version: [PDF v02](en/main.pdf) · [Source](en/main.tex) · [Examples](SCOPE.md)

How much does restricting the number of variables in each equation simplify variable ordering? For the affine sign cubes studied here, at most two variables per equation suffice for a polynomial-time algorithm to find an optimal common order. With three variables allowed, testing an order and deciding whether a suitable one exists are both coNP-complete for every fixed degree budget of at least four. The cost measures explicit triangular representations, not running time. See also the [companion paper](../affine-cubes/).

## Scope of formal verification

[Lean sources](lean/) · [Source ZIP](lean-source.zip) · [Audit commands](lean/Audit.lean) · [Signatures and axioms](audit.log) · [Build log](build.log) · [Checksums](SHA256SUMS)

The Lean 4.24.0 audit checks 29 local declarations using only subsets of `propext`, `Classical.choice` and `Quot.sound`. Of these, 27 apply to the manuscript. The two auxiliary checks `Arity121.noise` and `Arity121.recover` concern an earlier five-value construction, not the four-value argument here.

| Sources | Selected steps |
| --- | --- |
| [Arity121](lean/Check119/Arity121.lean), [ArityCheck121](lean/Check119/ArityCheck121.lean) | Sum and difference identities, offsets and embedding calculations |
| [Four121](lean/Check119/Four121.lean) | Sign constraints, four-value recovery, cycle separation and projection |
| [Stagger121](lean/Check119/Stagger121.lean) | Capacity bounds and inequalities for branch costs |

The graph algorithms, construction of the representations, complexity reductions and their composition rely on the written proofs. Internal AI-assisted checks are not external peer review.

## Reproduce

From this directory, build the English manuscript and the independent Lean project using the pinned dependencies. For Chinese, run XeLaTeX three times on `main.tex` in `zh/`.

```sh
shasum -a 256 -c SHA256SUMS
cd en/v04
export SOURCE_DATE_EPOCH=1797609600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3; do pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex || exit 1; done
cd ../../lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The [MIT license](lean/LICENSE) applies only to the original Lean code, not the paper or third-party dependencies.
