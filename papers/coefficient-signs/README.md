# What coefficient signs reveal about variable order in triangular representations

Jiming Zhang · Research preprint · [English PDF](en/main.pdf) · [LaTeX](en/main.tex) · [Scope and examples](SCOPE.md)

How much information does an ordering rule lose by ignoring coefficient signs? In a ring of $m$ pairs of variables, changing four signs in one quadratic leaves the supports and absolute coefficients unchanged but lowers the best degree peak from $4^m$ to eight. Even two minimum-fill completions of the same graph can give very different optima. These are bounds on explicit representations, not solver timings.

[中文译稿](zh/main.pdf) · [中文源码](zh/main.tex)

In the proof of Lemma 8 on page 11, compare coefficients by **absolute value** at the positions where the assignments differ. See the [clarification](CLARIFICATION_v06.md). The Chinese translation makes this explicit.

## Scope of formal verification

[Lean sources](lean/) · [Source ZIP](lean-source.zip) · [Audit commands](lean/Audit.lean) · [Signatures and axioms](audit.log) · [Build log](build.log) · [Checksums](SHA256SUMS)

Lean 4.24.0 checks 44 selected declarations in 12 modules. One uses no axioms; the others use subsets of `propext`, `Classical.choice` and `Quot.sound`.

| Sources | Selected steps |
| --- | --- |
| [Cover bounds](lean/Check119/OrbitVCover.lean), [exact chains](lean/Check119/OrbitVExact.lean), [root counts](lean/Check119/SignPairCover.lean) | Prefix fibers, realization and sparse root estimates |
| [Ring](lean/Check119/SignPairRing.lean), [intervals](lean/Check119/Interval126.lean) | Decoding and inequalities used in the completion argument |
| [Dense family](lean/Check119/SignPairDense.lean), [squarefree chains](lean/Check119/SqSign126.lean), [orders](lean/Check119/SqSign126Order.lean) | Recurrences, cancellation and ordering bounds |
| [Term counts](lean/Check119/DenseTerm126.lean) | Witness points and a linear lower bound given the decomposition interface |

See the [scope note](SCOPE.md) for the per-coordinate interpretation of Theorem 4 and the distinction between charging occurrences and sharing equations. The full statements, including order counts, the passage from expanded equations to the term-count interface and the complexity bounds, rely on written arguments. Internal AI-assisted checks are not external peer review.

## Reproduce

From this directory:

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

The [MIT license](lean/LICENSE) applies only to the original Lean code, not the paper or third-party dependencies.
