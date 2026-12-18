# Fill budgets and the size of triangular and lexicographic representations

Jiming Zhang · Research preprint · [English v06](en/main.pdf) ([source](en/main.tex)) · [中文 v05](zh/main.pdf) ([源码](zh/main.tex))

[Version notes](NOTES.md) · [Lemma 3: fixed order / 引理 3：固定读序](SCOPE_v06_zh_v05.md) · [Earlier edition and proofs](../)

For both systems the best reduced lexicographic basis has $\Theta(n^2+k2^k)$ expanded terms under fill budget $b$, where $n=2L+1$ and $k=\max(1,L-b)$. Even among zero-fill orders of the unshifted system, the position of the join distinguishes three growth rates. In Lemma 3, the prefix and the basis must refer to the **same order**. The bounds concern representation size, not solver runtime.

## Partial Lean verification

[Source](lean/) · [ZIP](lean-source.zip) · [Build](build.log) · [Audited statements](lean/Audit.lean) · [Types and axioms](audit.log) · [Checksums](SHA256SUMS)

The archive contains nine modules. Of the 34 audited declarations, 29 are cited here as checks of proof steps: eight in Fill122, two in CrossOrd122, six in Quad126 and thirteen in Raw126 (excluding Hwidth). These include path counting, lexicographic comparisons, coefficient identities and signs. In Raw126, Bpos covers positive powers for exponents at least two; Bzero treats the constant coefficient separately. The full normal-form arguments, counts of surviving terms and optimization results rely on the paper proofs.

From this directory, use TeX Live and elan:

```sh
shasum -a 256 -c SHA256SUMS
export SOURCE_DATE_EPOCH=1797609600 FORCE_SOURCE_DATE=1 TZ=UTC
(cd en && for pass in 1 2 3; do pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex || exit 1; done)
(cd zh && for pass in 1 2 3; do xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex || exit 1; done)
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The [MIT license](lean/LICENSE) applies only to the original Lean code, not the manuscripts or third-party dependencies. Generative AI tools assisted with proofs, Lean code and drafting. Internal AI-assisted review is not external peer review.
