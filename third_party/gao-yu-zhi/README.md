# Third-party code: Gao, Yu and Zhi's formalization (ported), and a library derived from it

Nothing in `GaoYuZhi/` is original to this project except `Interface.lean`.

## What is here

1. **89 modules ported from**

   - Minbo Gao, Tianshi Yu and Lihong Zhi, *explicit-linear-system-game-formalization*
   - https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   - commit `714041680d5a7125d0f475d63241e433fce65713`
   - accompanying their paper *An Explicit Counterexample to Tsirelson's
     Problem via a Linear System Game*, arXiv:2610.10248

   These are the files directly under `GaoYuZhi/` other than `Interface.lean`
   and `MatrixKit.lean`. The mathematics and the original Lean proofs are
   theirs.

2. **`GaoYuZhi/MatrixKit.lean` and `GaoYuZhi/MatrixKit/` (11 modules, about
   10,300 lines).** A support library on matrices: Hilbert-Schmidt and operator
   norms, Markov and completely positive maps, projections, spectral cuts,
   polar decomposition, a Cheeger inequality, matrix units. An AI agent wrote
   it to replace about 160 further ported modules by shorter proofs against
   Mathlib. It was written with the ported files in view and is **not
   independent of them**: counting only lines of at least 50 characters,
   between 8% and 47% of each MatrixKit file coincides verbatim with a line of
   the port or of upstream (for example 164 of 926 such lines in
   `Projections.lean`, 150 of 466 in `Basic.lean`, 123 of 261 in
   `Extras.lean`). We therefore treat MatrixKit as derived from Gao, Yu and
   Zhi's work and keep it here with the port.

3. **`GaoYuZhi/Interface.lean`**, ours: the single module through which the
   rest of the repository reaches this directory.

## Licence

**The upstream repository has no licence file.** No licence is claimed or
granted here for the files in items 1 and 2. They are redistributed, with
credit, so that the proofs in this repository can be rebuilt by anyone; the
copyright in the upstream material remains with its authors, and the `LICENSE`
file at the root of this repository does not cover this directory. The authors
have not been contacted. If you are one of them and want this directory
changed or removed, open an issue on this repository.

## What was changed in the port

Upstream pins Lean v4.35.0-rc3. This project is on Lean v4.28.0 with Mathlib
v4.28.0, so the files were ported backwards to that toolchain by an AI agent
(OpenAI Codex). The port changes proofs where the older Lean or Mathlib needed
it. Statements are meant to be unchanged, but **no one has compared the ported
statements with upstream line by line**. A second AI agent then removed the
ported modules and declarations that the theorem built here does not use, and
trimmed unused theorems from six of the remaining files. Module names were
changed from upstream's to `GaoYuZhi.X`; the Lean namespace is
`MIPStar.Connes.AltPort`. `notes/AltPort/README.md` at the root of the
repository is the porting agent's own description of the original, larger
port.

## How the rest of the repository uses it

Through one module only. `GaoYuZhi/Interface.lean` re-exports six of the
ported modules (which import the other 83) and the MatrixKit library. No
module under `Connes/` imports any other `GaoYuZhi` module; `lake build`
would still succeed if that were violated, so the claim is checked by

```sh
grep -rhE '^(public )?import GaoYuZhi' Connes | sort -u
```

which prints only `GaoYuZhi.Interface`. `Connes/GyzInterface.lean` lists the
results taken from the ported modules, in four groups: resolvent coverage and
spectral rounding; projection improvement and the orthogonal selection of
Alekseev, Liu and Thom; their Lemma 4.2; and their high-line rectangles and
class matrix units.

## Planned replacement

Once this project is ported to upstream's own toolchain, the ported modules
are to be replaced by a pinned Lake dependency on the upstream repository.
See `PALOMAR.md`.

## Code derived from theirs outside this directory

Seventeen modules under `Connes/` adapt proofs from the same formalization,
or share several lines with it, while being part of our own development and
depending on it: `Block/Polar`, `Cover/Coverage`, `Cover/Repair`,
`Cover/Selection`, `Cut/Common`, `FineCut/Straddle`, `FineCut/Window`,
`Lines/Algebra`, `Move/Locate`, `Refine/Algebra`, `Refine/Geometry`,
`Refine/History`, `SmoothCover/Family`, `SmoothCover/Route`,
`SmoothCover/Spectral`, `Stack/Transport`, `Twins/Signs`. They could not be
moved here without reversing the direction of the imports. The same position
on licence applies to the parts of them that are taken from upstream. The
list was made mechanically by an AI (file headers that say so, and a search
for shared lines) and is not a legal judgement.
