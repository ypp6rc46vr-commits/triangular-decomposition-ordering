# Triangular equations for affine cubes

**Degree thresholds, rational descent and the cost of finding an order**

Jiming Zhang · Research preprint · [English PDF](en/main.pdf) · [LaTeX](en/main.tex) · [Model and quantifiers in Lemma 6.1](SCOPE.md)

[中文译稿](zh/main.pdf) · [中文源码](zh/main.tex) · [Clarifications for the English paper](SCOPE_ADDENDUM_v05.md)

The Chinese translation includes a worked comparison of the prefixes $U$ and $(U,Y)$ in the eight-point example. The algorithm attaining the approximation factor $4/3$ assumes the components and their roles in the construction are given.

For invertible rational affine images of sign cubes, testing a prescribed order and deciding whether a suitable order exists are polynomial-time problems for degree budgets up to three. Both decisions are coNP-complete for each fixed budget of four or more. The paper also separates deciding the value from finding an order, and compares rational and complex coefficients for a different input model. The cost is a property of an explicit representation, not a solver runtime.

## Scope of formal verification

[Lean sources](lean/) · [Source ZIP](lean-source.zip) · [Audit commands](lean/Audit.lean) · [Signatures and axioms](audit.log) · [Build log](build.log) · [Checksums](SHA256SUMS)

The Lean 4.24.0 audit checks 54 local declarations. Three use no axioms; the others use subsets of `propext`, `Classical.choice` and `Quot.sound`. The audit lists exact hypotheses. Related auxiliary cases are included; not every declaration is a claim about the full construction.

| Sources | Selected steps |
| --- | --- |
| [Cube121High](lean/Check119/Cube121High.lean), [Cube121Star](lean/Check119/Cube121Star.lean) | Sign constraints, fibers and the star example |
| [Order122Root](lean/Check119/Order122Root.lean), [Order122Search](lean/Check119/Order122Search.lean) | Conjugate roots, coloring and the assignment-selection rule |
| [Affine122](lean/Check119/Affine122.lean), [Sparse126](lean/Check119/Sparse126.lean) | Coordinate separation, replacement identities and sparse inverse calculations |
| [CubeOrd121](lean/Check119/CubeOrd121.lean) | Product fibers, pruning and isolation calculations |

The height argument for nonmonic branches, interpolation, field construction, rational descent, certificate complexity and the complete reductions rely on the written proofs. Internal AI-assisted checks are not external peer review.

## Reproduce

Use this directory as the starting point. Build this Lean project separately from the other papers. The dependencies are pinned in the project manifest.

```sh
shasum -a 256 -c SHA256SUMS
cd en
export SOURCE_DATE_EPOCH=1797609600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3; do pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex || exit 1; done
cd ../zh
for pass in 1 2 3; do xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex || exit 1; done
cd ../lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The [MIT license](lean/LICENSE) applies only to the original Lean code. The manuscript and third-party dependencies are not covered.
