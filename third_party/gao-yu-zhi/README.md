# Third-party code: Gao, Yu and Zhi's formalization (ported), and a library derived from it

This directory retains the attribution and revision of the analysis code.
The proofs of four elementary parts of the matrix library have been
reworked in [Support](../../Support/README.md).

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

2. **`GaoYuZhi/MatrixKit.lean` and `GaoYuZhi/MatrixKit/` (11 modules).**
   These modules cover matrix norms, Markov and completely positive maps,
   projections, spectral cuts, polar decomposition, a Cheeger inequality
   and matrix units. The original MatrixKit replaced about 160 additional
   ported modules. It was written by an AI agent with the port in view.
   The earlier comparison at `a25633d` found substantial verbatim overlap
   with the authors' code. We continue to treat MatrixKit as derived work.

   Four files now provide compatibility layers. Of their 307 original
   public declarations, 299 are supplied by 15 [Support](../../Support)
   modules that depend on Mathlib alone. The remaining declarations are
   one scoped instance and seven adapters. The replacement proofs preserve
   the exported names and types. See [the method and its limitations](../../Support/README.md),
   including the use of the original signatures and defining conventions.

3. **`GaoYuZhi/Interface.lean`**, ours: the single module through which the
   rest of the repository reaches this directory.

## Source and licence

* **Where it came from.** The repository above is the one named in the paper (arXiv:2610.10248,
  §1.4, footnote 1, "Source repository"), and the commit pinned here,
  `714041680d5a7125d0f475d63241e433fce65713`, is the one the paper's Appendix B gives as its
  source release v0.1.0.
* **Upstream licence: MIT.** The authors added an MIT License to their repository on 2026-12-23
  (commit `5bc3b19813053aea60c7f3a1e4e58120393059b7`), after we asked about the licence. They
  confirmed to us by email that it also covers the v0.1.0 code ported and adapted here, which
  predates that commit. A verbatim copy is in [LICENSE](LICENSE). We thank them for this.
* **What it covers here.** The Lean files in items 1 and 2, including our changes to them, are
  under that MIT License. So are the parts of other files in this repository that are taken from
  upstream (listed below). `Interface.lean` and the rest of the repository are under the
  repository's own licences; see [NOTICE](../../NOTICE).
* **Why it is here.** The files are included, with credit, so that the proofs in this repository
  can be rebuilt by anyone and compared with their source.

## What was changed in the port

Upstream pins Lean v4.35.0-rc3. This project is on Lean v4.28.0 with Mathlib
v4.28.0, so the files were ported backwards to that toolchain by an AI agent.
The port changes proofs where the older Lean or Mathlib needed
it. Statements are meant to be unchanged, but **no one has compared the ported
statements with upstream line by line**. A second AI agent then removed the
ported modules and declarations that the theorem built here does not use, and
trimmed unused theorems from six of the remaining files. Module names were
changed from upstream's to `GaoYuZhi.X`; the Lean namespace is
`MIPStar.Connes.AltPort`. `notes/AltPort/README.md` at the root of the
repository is the original port's own description of the original, larger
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

## Code derived from theirs outside this directory

The earlier companion-only audit identified seventeen modules under
`Connes/` that adapt proofs from the same formalization,
or share several lines with it, while being part of our own development and
depending on it: `Block/Polar`, `Cover/Coverage`, `Cover/Repair`,
`Cover/Selection`, `Cut/Common`, `FineCut/Straddle`, `FineCut/Window`,
`Lines/Algebra`, `Move/Locate`, `Refine/Algebra`, `Refine/Geometry`,
`Refine/History`, `SmoothCover/Family`, `SmoothCover/Route`,
`SmoothCover/Spectral`, `Stack/Transport`, `Twins/Signs`. They could not be
moved here without reversing the direction of the imports. The parts of
them that are taken from upstream are under the same MIT License. The
list was made mechanically by an AI (file headers that say so, and a search
for shared lines) and is not a legal judgement.


The additional proofs for Double and Appendix B also use Gao, Yu and
Zhi's work. For example, `Connes/Remedy/` adapts Cheeger estimates,
`ShortPole` discusses high directions and polar completion, and the
rounding arguments in `ATCutCredit`, `ProbeWindow` and `Pulse` draw on
their spectral rounding construction. The files under `Connes/MatrixSupport/`
use interfaces, statements and, in some cases, proofs from the same
development. They fill gaps in the reduced interface. They are distinct
from the elementary reproofs under `Support/`.

The [line comparison](OVERLAP.md) flags other files to review, including
ones with matching theorem statements. It compares the current tree
with the pinned upstream commit and is reproducible with
[overlap.py](../../tools/analysis/overlap.py). Similarity alone cannot
establish authorship. Any part of the flagged files that is taken
from upstream is under the MIT License above (see [NOTICE](../../NOTICE)).
