# Peak degrees of rational triangular chains and Landau's function

Jiming Zhang · Preprint v02 · [English PDF](en/main.pdf) · [LaTeX](en/main.tex) · [中文译稿](zh/main.pdf) · [中文源码](zh/main.tex) · [Bilingual reading notes](READING_NOTE_v02.md) · [Checksums](SHA256SUMS)

The task is to describe a finite Galois-stable set of $s$ algebraic points in at least two coordinates using one monic triangular chain over the rationals. Repeated roots are allowed. The cost is the largest degree in a main variable, not the number of terms or the running time of a solver.

In a prescribed coordinate order the worst cost is Landau's function $g(s)$. For $s\ge 1024$, choosing the order reduces the worst cost to $g(\lfloor s/2\rfloor)$. Moving a highest-scoring coordinate to the front suffices for the upper bound; the remaining order can be left unchanged. This is a worst-case guarantee, not an optimality claim on each instance.

## Partial verification

The [Lean project](lean/) and [archive](lean-source.zip) contain 17 local modules. The [audit](audit.log) checks 21 declarations, including conditional counting, numerical bounds and results for the first example of Proposition 6. The source of `OrbitVTable` uses six direct mathlib imports in place of an unrelated dependency. The audited types and axiom lists match those from the full development.

The conversion from the Galois action to the input data for the half bound, rational descent, the additive monoid argument, the complete extremal constructions and the algorithm of Proposition 7 rely on paper proofs. AI tools assisted in proof development, Lean code and drafting. Internal checks are not external peer review.

Compile the sources three times in their respective directories with pdfLaTeX (English) or XeLaTeX (Chinese). For the [clean build](clean-build.log) and [declaration checks](lean/Audit.lean), run from here with elan installed:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The [MIT license](lean/LICENSE) applies only to original Lean code, not to papers or third-party dependencies.
