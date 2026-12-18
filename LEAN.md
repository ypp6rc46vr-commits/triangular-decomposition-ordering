# Formal verification index

The [fill budgets](papers/fill-budgets/), [affine cubes](papers/affine-cubes/), [sparse arity](papers/sparse-arity/) and [coefficient signs](papers/coefficient-signs/) papers have their own source archives, audits and proof indexes. Build each Lean project separately.

## Reachability

See [Audit.lean](lean/Audit.lean) for the exact commands and [audit.log](audit.log) for the resulting types and dependencies. The audit checks the declarations below, not the manuscript text, its references or claims of novelty. Some formal proofs follow different arguments from the written proofs.

## Manuscript scope

- The finite-table minimax, cover lower bound and interpolation results are separate proofs. Interpolation uses the same coefficient field; it does not descend automatically to the rationals.
- `Mix119.M1` is a counting theorem with uniform-fiber and partial-cover hypotheses. The transfer from a general polynomial representation with mixed orders is a written argument.
- The graph results use interval certificates. `FnOpt119.M3`, `F4` and `M4` verify numerical bounds, not the entire construction and expanded-term accounting.
- On paths, prefix fibers and extremal costs are verified. The shorter interpolant, unrestricted permutation recurrence and forest count are not certified by these declarations. The complexity measures describe representations in original coordinates, not a CAS implementation.

## Entry points

| Source | Declarations |
| --- | --- |
| [CyProjection](lean/Check119/CyProjection.lean) | `Cycle119.A` |
| [CyB](lean/Check119/CyB.lean) | `Cycle119.B` |
| [CyC](lean/Check119/CyC.lean) | `Cycle119.C` |
| [PathFiber](lean/Check119/PathFiber.lean) | `Path119.P1` |
| [PathCost](lean/Check119/PathCost.lean) | `Path119.P2` |
| [PathChain](lean/Check119/PathChain.lean) | `Path119.exact_chain`, `Path119.cost_exact` |
| [PathMaxCost](lean/Check119/PathMaxCost.lean) | `Path119.C_min`, `Path119.C_max` |
| [PathMaxCount](lean/Check119/PathMaxCount.lean) | `Path119.count_worst`, `Path119.peo_count` |
| [FnExact](lean/Check119/FnExact.lean) | `Fn119.Graph.F2` |
| [FnCharge](lean/Check119/FnCharge.lean) | `Fn119.concrete` |
| [FnOptGraph](lean/Check119/FnOptGraph.lean) | `FnOpt119.F3_graph` |
| [MixTreeMain](lean/Check119/MixTreeMain.lean) | `Mix119.M1` |
| [OrbitVTable](lean/Check119/OrbitVTable.lean) | `Orbit119.minimax` |
| [OrbitVCover](lean/Check119/OrbitVCover.lean) | `Orbit119.coverPeak` |
| [OrbitVExact](lean/Check119/OrbitVExact.lean) | `Orbit119.exactChain` |
| [OrbitVInput](lean/Check119/OrbitVInput.lean) | `Orbit119.four_spec`, `Orbit119.exponential` |
| [OrbitVRat](lean/Check119/OrbitVRat.lean) | `Orbit119.bestRat` |
| [OrbitVComplex](lean/Check119/OrbitVComplex.lean) | `Orbit119.bestComplex` |
| [OrbitVAudit](lean/Check119/OrbitVAudit.lean) | `Orbit119.greedyGap` |
| [OrbitVChoice](lean/Check119/OrbitVChoice.lean) | `Orbit119.bestRatSide` |
| [FnRatioSingle](lean/Check119/FnRatioSingle.lean) | `FnOpt119.M4` |
| [FnRatio](lean/Check119/FnRatio.lean) | `FnOpt119.M3`, `FnOpt119.F4` |
| [PathCharge](lean/Check119/PathCharge.lean) | `Path119.charged` |
| [PathMaxPeo](lean/Check119/PathMaxPeo.lean) | `Path119.peo_C` |
