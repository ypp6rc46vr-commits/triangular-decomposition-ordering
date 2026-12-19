# Fill budgets and the size of triangular and lexicographic representations

Jiming Zhang · **[Current paper and proof package](v06/)** · [English PDF](v06/en/main.pdf) · [LaTeX](v06/en/main.tex) · [中文译稿](v06/zh/main.pdf) · [中文源码](v06/zh/main.tex)

## Archived verification package

The notes below describe the earlier proof snapshot in this directory. See the [version archive](../../ARCHIVE.md) for its text and corrections.

For the systems in Theorem 1, let $n=2L+1$ and allow at most $b$ fill edges. Put $k=\max(1,L-b)$. The minimum peak sum of main degrees in a common order is $2^k$. The minimum expanded term count is $\Theta(n+2^k)$ for triangular representations and for pure lexicographic bases without a reduction requirement. For the specified translated family, the minimum for reduced bases is $\Theta(n^2+k2^k)$.

In the introduction, earlier entry on the second path refers to a smaller **index along that path**, not an earlier step in the global reading order. A monomial appearing in two basis polynomials counts twice. The results concern explicit representations in the original coordinates, not solver time or compressed circuits.

## What Lean checks

[Source tree](lean/) · [ZIP](lean-source.zip) · [Audit commands](lean/Audit.lean) · [Types and axioms](audit.log) · [Build log](build.log) · [Checksums](SHA256SUMS)

The audit covers 20 declarations in Lean 4.24.0. Their axiom dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. The statements in the audit specify the hypotheses.

| Modules | Scope |
| --- | --- |
| [Fill122](lean/Check119/Fill122.lean) | Path counting under deletion and closure assumptions, budget inequalities and geometric sums. |
| [CySparse](lean/Check119/CySparse.lean), [SignPairCover](lean/Check119/SignPairCover.lean) | Positive-root bounds and finite cover inequalities. |
| [CrossOrd122](lean/Check119/CrossOrd122.lean) | Counting given an injective witness and a cover, and comparing lexicographic exponents. |
| [Quad126](lean/Check119/Quad126.lean) | A quadratic substitution, coefficient identities, nonvanishing, and integer inequalities for selecting positions. |

The passage to polynomial normal forms, counting distinct surviving terms, and optimizing over all orders are written proofs. The support modules are included for reproducibility. This archive is independent of the [reachability archive](../../lean/); do not overlay the source trees.

## Reproduce

From this directory, with TeX Live and elan installed:

```sh
shasum -a 256 -c SHA256SUMS
cd en
export SOURCE_DATE_EPOCH=1797609600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3; do pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex || exit 1; done
cd ../lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The [MIT license](lean/LICENSE) covers the original Lean code only, not the paper or third-party libraries. Generative AI tools assisted with proofs, Lean code and drafting. Internal AI-assisted checks are not external peer review.
