# Golf report, worker "fable"

Branch `golf/fable`, based on `main` at 4685e96. Nothing was pushed.

## Result

The default target (`lake build`, library `Connes`) no longer builds what no advertised theorem
uses, and the library files in my scope no longer print axioms as they build. Every statement
printed by the six `Check*.lean` files is unchanged, with the same axioms, except that the nine
`Carry` statements moved from `CheckTradeoff.lean` to `Deprecated/CheckCarry.lean`.

| | Before (4685e96) | After | Change |
|---|---:|---:|---:|
| Default target: modules in the import closure | 4,457 | 4,036 | −421 |
| Default target: lines of `.lean` | 463,979 | 385,739 | −16.9% |
| Default target: bytes of `.lean` | 21,066,739 | 17,414,195 | −17.3% |
| My scope (everything outside `GapFormal`, `AgyGap`, `LowerBd`): modules | 3,077 | 2,656 | −421 |
| My scope: lines | 355,580 | 277,340 | −22.0% |
| My scope: bytes | 16,157,894 | 12,505,350 | −22.6% |
| `Phase3Gap.Fjord` closure (the 3 × 3 chain): modules / lines / bytes | 2,709 / 322,077 / 14,643,962 | 2,336 / 249,684 / 11,247,572 | −373 / −22.5% / −23.2% |
| `DoubleGames` closure: modules / lines | 1,046 / 114,350 | 985 / 97,489 | −61 / −14.7% |
| `Clip57` closure: modules / lines | 604 / 79,204 | 544 / 64,290 | −60 / −18.8% |
| `GapFormal.Headlines` closure: modules / lines | 3,358 / 306,916 | 3,077 / 264,325 | −281 / −13.9% |
| `Deprecated` library (not a default target) | none | 1,072 files, 86,742 lines | |

### Build time

No quiet machine was available, so there is no clean before/after wall time. What was measured:

* **Before, full default build from a fresh clone:** 12,200 s wall (3 h 23 min) including five
  check files, peak 27.3 GB (job 1220-8122, run by the parent session on a loaded machine).
  The per-module times in its log sum to 41,423 s. The longest import chain is 9,799 s, and it
  runs through `Connes/GapFormal`, which is not my scope and still prints axioms in every file.
* **Same per-module times laid over the new import graph** (so this counts only the modules
  that left and the pruned imports, not faster modules): default target 41,423 → 37,210 s
  (−10%); my scope's roots (Fjord, Clip57, DoubleGames, the seven Tradeoff games)
  24,686 → 20,994 s (−15%), their longest chain 2,853 → 2,231 s (−22%).
* **Axiom printouts**, CPU time of one module compiled alone, old against new:
  `Phase3Gap/Fjord.lean` 300 s → 7 s; `Phase3Gap/SilkBundle.lean` 388 → 204 s;
  `Phase3Small/WeightedResults.lean` 34 → 6.5 s; `Phase3Gap/PilotSilkBundle.lean` 147 → 142 s.
  The cost of a printout grows with what the theorem depends on, so the gain sits in the
  modules late in the chain. A sample of 30 changed modules drawn in proportion to their build
  time showed no change within noise (CPU ratio 1.08 by sum, 0.93 by median): most build time is
  in modules that check tables, which this work did not touch.
* **After, my scope from a fresh clone:** 4,338 s wall for the build and 754 s for three check
  files (job 1220-6f8a). The machine was saturated while it ran: modules whose source did not
  change took 2.5 to 4.6 times their time in the "before" log. I do not have a comparable
  "before" for this number and it should not be read as one.
* **Deprecated library**, fresh clone: 2,624 s wall for the last run (job 1220-3475).

## Commits

| Commit | What it does |
|---|---|
| 4127a11 | Moves 423 unused modules to `Deprecated/Connes` and cuts the unused declarations of 651 staying modules into files of the same path under `Deprecated/Connes`. Adds the `Deprecated` library to `lakefile.toml` (not a default target). Splits the `Carry` checks out of `CheckTradeoff.lean` into `Deprecated/CheckCarry.lean`. Updates `tools/analysis/Replay.lean` (15 roots) and `check_tree.py`. |
| 915c65f | Removes 4,735 `#print axioms` lines from library files outside `GapFormal`, `AgyGap`, `LowerBd`, and from `Deprecated/`. |
| bcfb386 | Repairs found by the first builds: `Phase3Gap/SpokePrice.lean` (only `export` aliases, used by Fjord) stays with what it names; a module that lost a moved import now imports that module's Mathlib imports itself; two files no longer open a namespace that only a moved module declared. Final counts: 421 moved modules, 650 remainder files, 2,132 declarations cut. README, `Deprecated/README.md`, tool notes. |
| 98aa7b3 | `Deprecated/` files import every moved module and remainder file that their source originally saw through its imports. |
| (last) | README "Rebuilding" and this report. |

Commit 4127a11 does not build on its own (the repairs are in bcfb386). The verified states are
bcfb386 and later.

## What moved, and what supersedes it

| Group | Count | Superseded by |
|---|---:|---|
| `Carry` chain: `CarryGames`, `CarryTrade`, `CarryCut`, `CarryCharge`, `CarryShear`, `CarryWalk`, `ATCutMassFit/{Final,SixCover,Smoother}` | 9 modules | `Phase3Gap.Fjord.paper` (302 against 562), `trade` (346 / 612), `ten` (317 / 583), `eleven` (294 / 533), `thirteen` (317 / 571), `fourteen` (294 / 521), `seventeen` (290 / 484), `wing` (355 / 788): same game tables, same result types, smaller exponents. |
| Other whole modules in which no declaration is used: `Phase3Obstruction` 210, `Phase3Small` 44, `Phase3Gap` 39, `Phase3Wing` 30, top level 28, `Weighted` 12, `PinScore` 8, `Accel` 8, `RootSOS` 6, `Lines` 5, others 22 | 412 modules | Not each by a named theorem. They are alternative tolerances, schedules and tables; the versions that the Fjord and GapFormal theorems use stay. |
| Unused declarations cut from modules that stay | 2,132 declarations in 650 files | Unused. |

Nothing was deleted. `lake build Deprecated` builds all of it.

"Used" means: reachable from a root through the terms of statements and proofs, or named in
the source of a kept declaration (the references the compiler records, which also catch
unused `simp` arguments). Roots: every name printed by a `Check*.lean` file or checked in
`GapFormal/Headlines.lean`; every name cited in README, PORT.md, the paper, REVIEW.md and the
tool notes; every declaration of `Connes/GapFormal`, `Connes/AgyGap`, `Connes/LowerBd`, and
everything those files name.

## Judgement calls

1. **Paper exponents stay in main.** `Double.First.closed` (590), `Hinge.Flux.no`, `Skew.no`
   and the seven `Tradeoff.*.closed` (620, 591, 541, 579, 529, 492, 796) are implied by the
   Fjord theorems for the same tables. I kept them because the paper states those exponents,
   its prose proof supports only those, and Appendix B cites the seven as built.
2. **`Carry.*` moved.** The paper does not cite them. This changes `CheckTradeoff.lean`
   (nine statements and `Carry.no` now print from `Deprecated/CheckCarry.lean`), the root list
   of the replay tool (24 → 15) and one README paragraph. The saved logs still show the 24.
3. **All of `CheckFrontier.lean` counts as headline.** The README advertises only
   `Fjord.paper` from that file, but the check file prints about 95 games, so all stay.
4. **Unused declarations were moved, not deleted**, into remainder files, so that the
   `Deprecated` modules that use them still build.
5. **Names cited in the documents are roots** even when no check file prints them.
6. **Everything the other two workers' files reference was kept**, including what only their
   unused declarations reference, so their branches should merge without missing names. Once
   they trim, more of my scope becomes unused.
7. **Left untouched:** the 117 `Connes` files that use Lean's `module` keyword (mostly the
   reduced companion-game chain), `LeanMipstar`, `Support`, `third_party`.
8. **The build log of the library no longer carries per-module axiom lines** in my scope. The
   check files are the axiom report.
9. `CheckFrontier.lean` was added to the README's rebuild commands.

## Verification

All Lean runs went through `heavy`.

* **Default target, worktree at 98aa7b3:** `lake build Connes` finished with "Build completed
  successfully (12062 jobs)" (job 1220-271d; earlier runs 1220-9aeb, 1220-425b, 1220-3d12 and
  1220-f585 built the rest and found the three repairs). `lake build --no-build Connes` then
  reports all targets up to date with no tracked file modified (job 1220-fb53). This includes
  all of `GapFormal`, `AgyGap` and `LowerBd`, rebuilt against the trimmed modules.
* **Check files, worktree:** `Check` (1220-2047), `CheckTradeoff` (1220-443d), `CheckFrontier`
  (1220-d779), `CheckLowerBd` (1220-0c89), `CheckQuestions` (1220-6421), `CheckGapFormal`
  (1220-2be1). 196 axiom reports (7, 8, 162, 7, 1, 11): 195 are `[propext, Classical.choice,
  Quot.sound]` and one is `[propext, Quot.sound]`.
* **Statements unchanged:** the output of `Check` and `CheckTradeoff` equals
  `logs/phase3-fresh-check.log` and `logs/phase3-fresh-tradeoff.log` line for line apart from
  the `Carry` lines. The output of `CheckFrontier`, `CheckLowerBd`, `CheckQuestions` and
  `CheckGapFormal` equals, line for line, the output of the same files run on the unmodified
  build of 4685e96.
* **Fresh clone of the branch at bcfb386, no project build products** (job 1220-6f8a, exit 0):
  built `Phase3Gap.Fjord`, `Clip57`, `DoubleGames`, `Binary.Main` and the seven `Tradeoff`
  modules (10,378 jobs), then ran `Check`, `CheckTradeoff`, `CheckFrontier` and
  `data/double_check.py`. 177 axiom reports, all from the check files, all standard.
* **Deprecated, same clone at 98aa7b3** (job 1220-3475, exit 0): "Build completed successfully
  (11569 jobs)". It prints the nine `Carry` statements with standard axioms. The first attempt
  (1220-b3d8) failed in 17 files for missing imports; 98aa7b3 is the fix.
* `python3 -B tools/analysis/check_tree.py --logs logs` passes.

Not done: the full default target was not rebuilt from a fresh clone (its `GapFormal` chain
alone is about 2.7 hours of serial work); `tools/analysis/Replay.lean` and
`compare_matrixkit.py` were not rerun.

## Left in place or undone

* **`Connes/GapFormal`, `Connes/AgyGap`, `Connes/LowerBd` still hold 2,877 `#print axioms`
  lines.** They are on the longest chain of the default build. Removing them is the largest
  remaining saving in wall time and is the other workers' call.
  (`~/projects/connes-golf-notes/NOTE-fable-print-axioms.md`.)
* **Table-checking modules dominate my scope's build time** (`SilkBundle`, `PilotSilkBundle`,
  `Lane*Paths`, the `*Flags` and `*Vector` modules: 70 to 200 s each). I did not change proofs.
* **Imports were pruned only where a moved module was imported.** No general import
  minimisation, so the longest chain in my scope is still about 2,000 s of module time.
* **Paper-exponent theorems** (judgement call 1) could move if the paper is restated on the
  Fjord exponents.
* **35 untracked files in my worktree under `Deprecated/Connes/`** are leftovers of a first
  run of the transformation (one-line files that only import their `Connes` twin). They are
  not committed and are absent from a clone. The machine's rules forbid cleaning untracked files, and removing them
  another way was refused, so they are still there for the owner to delete (list:
  `git ls-files --others --exclude-standard Deprecated`).
* The scripts that computed the plan and rewrote the tree are in
  `~/projects/connes-golf-notes/fable-tools/`, not in the repo.
