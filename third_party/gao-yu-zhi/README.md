# Gao, Yu and Zhi on the Lean 4.35 branch

The finite-dimensional matrix analysis comes from Minbo Gao, Tianshi Yu and
Lihong Zhi's [Lean formalization](https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/tree/714041680d5a7125d0f475d63241e433fce65713)
accompanying [An Explicit Counterexample to Tsirelson's Problem via a Linear
System Game](https://arxiv.org/abs/2610.10248). Lake fetches `thom_game` at commit
`714041680d5a7125d0f475d63241e433fce65713` and Mathlib at
`16efc2c756299924184fe015f6384ad6538d42c7` on their common toolchain
`leanprover/lean4:v4.35.0-rc3`.

[Connes/GyzInterface.lean](../../Connes/GyzInterface.lean) lists all the direct
imports. They bring in additional upstream modules transitively. This branch
removes the earlier vendored backport to Lean 4.28 and its derived MatrixKit
library. Witness construction and the quantitative argument still depend on
upstream results. The fact that the package builds does not verify the
mathematics in the authors' paper or establish a comparison between versions.

## Attribution and unresolved rights

The pinned upstream repository has no licence file. No licence or permission to
redistribute their work is claimed. Their authors have not been contacted. A
separate dependency can still pose rights questions, in particular when a
registry archives the full dependency graph.

The earlier audit identified seventeen modules in `Connes/` that adapt proofs
from the same formalization or share lines with it. They are `Block/Polar`,
`Cover/Coverage`, `Cover/Repair`, `Cover/Selection`, `Cut/Common`,
`FineCut/Straddle`, `FineCut/Window`, `Lines/Algebra`, `Move/Locate`,
`Refine/Algebra`, `Refine/Geometry`, `Refine/History`, `SmoothCover/Family`,
`SmoothCover/Route`, `SmoothCover/Spectral`, `Stack/Transport` and `Twins/Signs`.
The same caution applies to those portions. See individual source comments
for citations including those in the additional game proofs. This list is
historical and may be incomplete. No licence decision has been made.

The additional game proofs also contain adaptations. Examples include
Cheeger estimates in [Remedy](../../Connes/Remedy), the use of high
directions and polar completion in [ShortPole](../../Connes/ShortPole),
and spectral rounding in [ATCutCredit](../../Connes/ATCutCredit),
[ProbeWindow](../../Connes/ProbeWindow) and [Pulse](../../Connes/Pulse).

The [line comparison](OVERLAP.md) uses the Lean 4.35 branch and the pinned
upstream Git objects. It is reproducible with
[overlap.py](../../tools/analysis/overlap.py). The count includes statements
and comments. Similarity alone cannot establish authorship, and changed
names or formatting can obscure an adaptation. A rights review remains
necessary before any public release.
