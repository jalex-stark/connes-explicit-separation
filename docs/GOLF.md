# Size reduction

Three passes made the Lean development smaller and faster to build without changing what it
proves. All three started from revision `4685e96` and worked on disjoint folders. This file
replaces the three working reports.

## Result

The default target is `lake build` (library `Connes` and the modules of the other libraries
that it imports).

| | Before (`4685e96`) | After | Change |
|---|---:|---:|---:|
| Default target: modules | 4,457 | 2,803 | −37% |
| Default target: lines of `.lean` | 463,979 | 339,518 | −27% |
| Default target: bytes of `.lean` | 21,066,739 | 15,093,448 | −28% |
| `Connes/GapFormal`: modules / lines / bytes | 1,349 / 101,301 / 4,487,811 | 242 / 68,920 / 2,877,282 | −82% / −32% / −36% |
| `Connes/LowerBd`: modules / lines / bytes | 28 / 6,952 / 413,969 | 5 / 1,904 / 132,224 | −82% / −73% / −68% |
| Import closure of `GapFormal.Headlines` and `GapFormal.Questions`: modules / lines | 3,358 / 306,916 | 1,867 / 223,152 | −44% / −27% |
| Import closure of `Phase3Gap.Fjord`: modules / lines | 2,709 / 322,077 | 2,336 / 249,684 | −14% / −22% |
| Import closure of `DoubleGames`: modules / lines | 1,046 / 114,350 | 985 / 97,489 | −6% / −15% |
| Import closure of `Clip57`: modules / lines | 604 / 79,204 | 544 / 64,290 | −10% / −19% |
| `Deprecated` library (not a default target): modules / lines | none | 1,166 / 93,910 | |
| Fresh default build, eight Lean threads | 3 h 23 min, peak 27.3 GB | 57 min 29 s, peak 27.5 GB | 3.5 times faster |

Both build times are of a fresh clone with compiled Mathlib and no project build products, on
the same machine, with `LEAN_NUM_THREADS=8`. The machine was busier during the earlier run, so
part of the gain in wall time is load and not source. The earlier run also included five check
files; the later one is the build alone (the six check files and two scripts took a further 11 min 36 s).

## What was done

### Unused modules and declarations moved to `Deprecated/`

Scope: everything outside `Connes/GapFormal`, `Connes/AgyGap` and `Connes/LowerBd`.

* 421 modules in which no declaration is used by an advertised theorem moved to
  `Deprecated/Connes`, among them the `Carry` chain, which `Phase3Gap.Fjord` supersedes with
  smaller exponents for the same game tables. Their nine statements moved from
  `CheckTradeoff.lean` to `Deprecated/CheckCarry.lean`.
* 2,132 unused declarations were cut from 650 modules that stay, into files of the same path
  under `Deprecated/Connes`.
* 4,735 `#print axioms` lines were removed from library files. Each one walks the whole
  dependency closure of its theorem (one module went from 300 s to 7 s without them). The
  check files print the axioms of every advertised theorem.
* "Used" means reachable from a root through the terms of statements and proofs, or named in
  the source of a kept declaration. Roots: every name printed by a check file or checked in
  `GapFormal/Headlines.lean`, and every name cited in the README, PORT.md, the paper,
  notes/REVIEW.md (then docs/REVIEW.md) and the tool notes.
* Kept although implied by the Fjord theorems: `Double.First.closed`, `Hinge.Flux.no`,
  `Skew.no` and the seven `Tradeoff.*.closed`, because the paper states their exponents.
* Left untouched: the 117 `Connes` files that use Lean's `module` keyword, `LeanMipstar`,
  `Support`, `third_party`.

Nothing in this scope was deleted. [Deprecated/README.md](../Deprecated/README.md) says what is
there and what supersedes it.

### `Connes/LowerBd`: 28 modules to 5

* The four-question exclusion (five modules) was removed: the five-question exclusion
  implies it.
* The 255 kB pre-expanded tree certificate for five questions (`FiveTrees`, the slowest
  module) was replaced by a 35 kB integer sum-of-squares certificate grouped by symmetry
  (`FiveData`, no imports), checked by the kernel in three small modules that build in
  parallel (`FiveCert0`, `FiveCert1`, `FiveCert`).
* The eighteen modules that import Mathlib were merged into `Bits.lean`, which saves
  seventeen loads of Mathlib.
* The seven checked statements, `local_products` and `ternary_gap` are unchanged, and
  `CheckLowerBd.lean` is unchanged. Removed with their helpers: the quantitative five-question
  bound `five_gap` and `five_winner`, which no advertised statement used.
* Build of `Connes.LowerBd.Bits` from nothing, three threads: 217 s before, 88 s after.

### `Connes/GapFormal`: 1,349 modules to 242

* Files were grouped by topic (1,113 files into 168 in one pass) and imports pruned: the
  longest chain of imports inside the folder went from 886 files to about 130.
* 2,680 intermediate `#print axioms` lines were removed. `Headlines.lean` and the check files
  keep theirs.
* Shorter proofs of the same statements, among them:
  * the four stored tables of square roots replaced by one checked Newton recurrence;
  * homogeneous repetition obtained from the independent product theorem, not proved by a
    second induction;
  * Bernstein coefficient tables replaced by sign checks after clearing a positive
    denominator;
  * attainment of the commuting value replaced by a maximum over the closure of the finite
    probability tables, which drops the NPA compactness modules from the closure;
  * the padded ticket game bounded with the original `Dinur.Ticket` gap of 2⁻²⁷⁶, which drops
    a separate 270-bit proof (105 modules) from the closure;
  * one proof shared between the two decoding geometries for covariance, rank and array
    distance.
* Unused helpers were removed (for example 113 unreachable declarations in one audit, 328
  unused local notations in another).
* Outside the folder: `Connes/AgyGap` lost `FastFoldMeridian` and `MeridianProfiles` and the
  declarations of `AgyTicket` that nothing used (`q_bound`, `ticket_result`,
  `ticket_summary`).
* The twelve statements that `CheckQuestions.lean` and `CheckGapFormal.lean` print, the five
  definitions the latter prints, and the examples in `Headlines.lean` are unchanged. Only the
  import lines of `Headlines.lean` differ.

### Integration

* The three branches merged without textual conflict.
* After the `GapFormal` reduction no root imported 94 further `Connes` modules. They moved
  unchanged to `Deprecated/Connes` (see its README), and seven `LeanMipstar` modules were
  then built only by `lake build Deprecated` (`Connes/Attain` has since brought the six `NPA`
  modules back into the default build).
* `tools/analysis/check_tree.py` now requires that every `Connes` module is imported by a
  root, that nothing outside `Deprecated` imports it, and that every other local module is
  reached from a root or from `Deprecated`.

## Verification of the merged tree

Run on a fresh clone of the merged tree at `f844208` (this revision differs from it in
documentation and logs only), after `lake exe cache get`, with `LEAN_NUM_THREADS=8`:

| Step | Result | Wall time | Peak memory |
|---|---|---:|---:|
| `lake build` | "Build completed successfully (10829 jobs)", no error, no `sorry` warning | 57 min 29 s | 27.5 GB |
| `Check`, `CheckTradeoff`, `CheckFrontier`, `CheckLowerBd`, `CheckQuestions`, `CheckGapFormal` | all exit 0; 196 axiom reports (7, 8, 162, 7, 1, 11), 195 of them `[propext, Classical.choice, Quot.sound]` and one `[propext, Quot.sound]` | 21, 64, 553, 15, 8 and 29 s | 1.0 GB |
| `data/double_check.py`, `tools/analysis/check_tree.py --logs logs` | pass | | |
| `lake build Deprecated` | "Build completed successfully (11598 jobs)"; prints the nine `Carry` statements with the standard axioms | 25 min 17 s | 9.1 GB |

Logs: [build](../logs/golf-fresh-build.log), [checks](../logs/golf-fresh-checks.log),
[Deprecated](../logs/golf-fresh-deprecated.log).

Statements: the output of `Check.lean`, `CheckLowerBd.lean`, `CheckQuestions.lean` and
`CheckGapFormal.lean` is, character for character, the block that the same file printed in
`logs/phase3-fresh-check.log`, `logs/port-lower.log`, `logs/port-questions.log` and
`logs/port-gapformal.log` before the reduction. The output of `CheckTradeoff.lean` is that of
`logs/phase3-fresh-tradeoff.log` without the `Carry` lines. No log of `CheckFrontier.lean`
from before the reduction is in the repository; its file and every definition outside
`GapFormal` and `LowerBd` are textually unchanged. `LeanMipstar/Game/Defs.lean` is unchanged,
as are all of `LeanMipstar`, `Support` and `third_party`.

## Left for later

* The 117 `module`-keyword files and the table-checking modules (`SilkBundle`,
  `PilotSilkBundle`, `Lane*Paths`, the `*Flags` and `*Vector` modules, 70 to 200 s each) were
  not touched. They now dominate the build.
* Imports outside `GapFormal` were pruned only where a moved module was imported.
* The paper-exponent theorems could move to `Deprecated` if the paper were restated on the
  Fjord exponents.
* `tools/analysis/Replay.lean` and `compare_matrixkit.py` were not rerun on the merged tree.
* The saved logs under `logs/` other than `golf-*` are of earlier layouts.
