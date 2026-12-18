# Long lines shared with the upstream dependency

The comparison uses the Lean files under `ThomGame` at `714041680d5a7125d0f475d63241e433fce65713`.
It counts distinct lines of at least 50 characters after stripping leading and
trailing whitespace. It skips imports and lines that start with `--`. It counts
statements, definitions and block comments as well as proofs. Even independent
proofs of the same statements can share lines. Conversely, renaming and other
changes can conceal reuse. Read the [attribution notes](README.md) together
with these counts. The table lists files with at least 3 matching lines.

Run `python3 tools/analysis/overlap.py .lake/packages/thom_game` from the repository root.
Append `--minimum 1` to include files with only one or two matches.

| Module | Matching lines | Eligible lines |
|---|---:|---:|
| [`Connes/ATCutCredit/Rounding.lean`](../../Connes/ATCutCredit/Rounding.lean) | 17 | 28 |
| [`Connes/ATCutMass/Path.lean`](../../Connes/ATCutMass/Path.lean) | 5 | 41 |
| [`Connes/Block/Polar.lean`](../../Connes/Block/Polar.lean) | 5 | 57 |
| [`Connes/CapPrice/Clamp.lean`](../../Connes/CapPrice/Clamp.lean) | 3 | 24 |
| [`Connes/Charge/Cap.lean`](../../Connes/Charge/Cap.lean) | 5 | 22 |
| [`Connes/Cover/Coverage.lean`](../../Connes/Cover/Coverage.lean) | 11 | 35 |
| [`Connes/Cover/Final.lean`](../../Connes/Cover/Final.lean) | 3 | 9 |
| [`Connes/Cover/Repair.lean`](../../Connes/Cover/Repair.lean) | 4 | 19 |
| [`Connes/Cover/Selection.lean`](../../Connes/Cover/Selection.lean) | 4 | 44 |
| [`Connes/FineCut/Straddle.lean`](../../Connes/FineCut/Straddle.lean) | 5 | 29 |
| [`Connes/FullCap/Split.lean`](../../Connes/FullCap/Split.lean) | 4 | 17 |
| [`Connes/HighClip/Saturate.lean`](../../Connes/HighClip/Saturate.lean) | 5 | 37 |
| [`Connes/LiftCut/Embed.lean`](../../Connes/LiftCut/Embed.lean) | 4 | 31 |
| [`Connes/Lines/Algebra.lean`](../../Connes/Lines/Algebra.lean) | 4 | 55 |
| [`Connes/Moment/Clip.lean`](../../Connes/Moment/Clip.lean) | 4 | 28 |
| [`Connes/Move/Locate.lean`](../../Connes/Move/Locate.lean) | 3 | 27 |
| [`Connes/ProbeWindow/Path.lean`](../../Connes/ProbeWindow/Path.lean) | 5 | 41 |
| [`Connes/ProbeWindow/Rounding.lean`](../../Connes/ProbeWindow/Rounding.lean) | 17 | 33 |
| [`Connes/Pulse/Rounding.lean`](../../Connes/Pulse/Rounding.lean) | 17 | 31 |
| [`Connes/Refine/Algebra.lean`](../../Connes/Refine/Algebra.lean) | 4 | 56 |
| [`Connes/Refine/Geometry.lean`](../../Connes/Refine/Geometry.lean) | 4 | 45 |
| [`Connes/Refine/History.lean`](../../Connes/Refine/History.lean) | 4 | 51 |
| [`Connes/Remedy/Corner.lean`](../../Connes/Remedy/Corner.lean) | 21 | 37 |
| [`Connes/Remedy/Full.lean`](../../Connes/Remedy/Full.lean) | 6 | 11 |
| [`Connes/Remedy/Median.lean`](../../Connes/Remedy/Median.lean) | 8 | 17 |
| [`Connes/Remedy/SelfAdjoint.lean`](../../Connes/Remedy/SelfAdjoint.lean) | 3 | 22 |
| [`Connes/RootCover/Energy.lean`](../../Connes/RootCover/Energy.lean) | 4 | 49 |
| [`Connes/RootFlux/Energy.lean`](../../Connes/RootFlux/Energy.lean) | 4 | 41 |
| [`Connes/RootFlux/Step.lean`](../../Connes/RootFlux/Step.lean) | 3 | 44 |
| [`Connes/RootSOS/HS.lean`](../../Connes/RootSOS/HS.lean) | 3 | 46 |
| [`Connes/SmoothCover/Family.lean`](../../Connes/SmoothCover/Family.lean) | 7 | 39 |
| [`Connes/SmoothCover/Raw.lean`](../../Connes/SmoothCover/Raw.lean) | 3 | 73 |
| [`Connes/SmoothCover/Route.lean`](../../Connes/SmoothCover/Route.lean) | 4 | 44 |
| [`Connes/SmoothCover/Spectral.lean`](../../Connes/SmoothCover/Spectral.lean) | 4 | 25 |
| [`Connes/Stack/Edit.lean`](../../Connes/Stack/Edit.lean) | 3 | 31 |
| [`Connes/Twins/Product.lean`](../../Connes/Twins/Product.lean) | 3 | 48 |
| [`Connes/Vary/Weighted.lean`](../../Connes/Vary/Weighted.lean) | 3 | 30 |
| [`Connes/Wide/Path.lean`](../../Connes/Wide/Path.lean) | 5 | 42 |
