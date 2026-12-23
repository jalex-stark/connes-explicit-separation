# Building and checking

This page has two parts: building one group of results on its own, and the full build with all checks.

## Building one headline group

Each group needs only part of the `Connes` library. Start from a fresh clone, fetch the Mathlib cache once, then build the group's module and run its check file:

```sh
lake exe cache get
lake build <module>
lake env lean -j1 -s 65536 <CheckFile>.lean
```

| Group | `lake build` | Build time | Build peak | Check | Check time | Check peak |
|---|---|---:|---:|---|---:|---:|
| Lower bounds (`LowerBd.*`) | `Connes.LowerBd.Bits` | 1 min 5 s | 5.8 GB | `CheckLowerBd.lean` | 16 s | 5.5 GB |
| Main 3 × 3 game D (`Double.First.closed`) | `Connes.DoubleGames` | 14 min 49 s | 6.8 GB | `Check.lean` (also needs game C) | | |
| Game C (`Clip57.separation`) | `Connes.Clip57` | 9 min 35 s | 7.1 GB | `Check.lean` (also needs game D) | | |
| Games D and C together | `Connes.Clip57 Connes.DoubleGames` | 17 min (9 min 35 s + 7 min 24 s) | 7.1 GB | `Check.lean` | 22 s | 5.9 GB |
| `GapFormal.questions31` | `Connes.GapFormal.Questions` | 37 min 56 s | 9.5 GB | `CheckQuestions.lean` | 9 s | 6.0 GB |
| `GapFormal.scale_price` | `Connes.GapFormal.ScalePrice` | 45 min 35 s | 9.4 GB | | | |
| `scale_price` with the other GapFormal headlines | `Connes.GapFormal.Headlines` | 46 min 58 s | 9.5 GB | `CheckGapFormal.lean` | 32 s | 6.3 GB |
| Everything in the default build | (none: `lake build`) | about 58 min | 27.5 GB | all `Check*.lean` | | |

How these were measured (December 2026, Apple silicon Mac Pro, Lean run with `LEAN_NUM_THREADS=8`):

* Each group row was built in its own fresh worktree, after `lake exe cache get` and with nothing else of this repo built.
* Times are wall-clock times.
* Peaks for the group rows are the largest resident set of any single process, as reported by `/usr/bin/time -l`. Lake runs several Lean processes at once, so the machine's total can be higher. The largest total over all six group builds, run one after another, was 14.5 GB.
* The last row is the whole-tree peak of a full `lake build`, measured before the non-headline games moved to `Deprecated/`. The default build is smaller now; see the next section.
* `Check.lean` imports both `Connes.Clip57` and `Connes.DoubleGames`. For games D and C together, the second build reused what the first had built.

## Full build and all checks

Install `elan` and use a checkout of the revision under review. The toolchain is Lean v4.28.0; the manifest pins Mathlib to `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Set `LEAN_NUM_THREADS` to limit build parallelism on a smaller machine.

```sh
lake exe cache get
lake build
lake env lean -j1 -s 65536 Check.lean
lake env lean -j1 -s 65536 CheckTradeoff.lean
lake env lean -j1 -s 65536 CheckFrontier.lean
lake env lean -j1 -s 65536 CheckLowerBd.lean
lake env lean -j1 -s 65536 CheckQuestions.lean
lake env lean -j1 -s 65536 CheckGapFormal.lean
lake env lean -j1 -s 65536 CheckHalfGap.lean
python3 -B data/double_check.py
python3 -B tools/analysis/check_tree.py --logs logs
```

What each check file prints (statements and axiom dependencies; `Clip57.sizes` has its axioms printed but not its statement, and auxiliary lemmas such as `LowerBd.ternary_gap` and `LowerBd.local_products` are not printed):

| File | Theorems |
|---|---|
| `Check.lean` | Games D and C: `Double.First.closed`, `Double.First.uniform`, `Binary.necessary`, `Clip57.separation`, `Clip57.sizes`; the definitions of the values; a byte-for-byte comparison of the evaluated game D with `data/double_table.txt` |
| `CheckTradeoff.lean` | The seven `Tradeoff.….closed` theorems, with the evaluated sizes and counts of their tables |
| `CheckFrontier.lean` | The eight `Phase3Gap.Fjord` theorems (`paper` for game D at exponent 302, and the seven further tables) |
| `CheckLowerBd.lean` | The `LowerBd` theorems |
| `CheckQuestions.lean` | `GapFormal.questions31` |
| `CheckGapFormal.lean` | `GapFormal.scale_price`, `scale_price_bytes`, `correlated_power` |
| `CheckHalfGap.lean` | `GapFormal.HalfGap.half_gap_bytes`, restated with the message lengths written out |

`lake build` builds the `Connes` library and what it imports: 2,422 modules (2,294 in `Connes`, 101 in `third_party/gao-yu-zhi`, 15 in `Support`, 12 of the 21 in `LeanMipstar`), as counted by `check_tree.py`. It does not build [Deprecated](../Deprecated/README.md) (1,671 files of superseded or unused material), which builds on request with `lake build Deprecated`.

**Cost.** Allow about one hour and 32 GB of memory at eight threads. The last full measurement, on the tree as it was at revision `f844208` (2,803 modules, before the non-headline games moved to `Deprecated`), was:

| Step | Wall time | Peak memory |
|---|---:|---:|
| `lake build` | 57 min 29 s | 27.5 GB |
| the six check files, `double_check.py` and `check_tree.py` | 11 min 36 s (`CheckFrontier.lean` alone 9 min 13 s) | 1.0 GB |
| `lake build Deprecated`, after the above | 25 min 17 s | 9.1 GB |

Fewer threads should need less memory and more time; that was not measured.

The current, smaller tree (after the move) was built in full once, by the step that made the move: default build, the six check files, `check_tree.py`, `double_check.py` and `lake build Deprecated` all exited 0, with a peak of 28.5 GB at eight threads; the log of that full build was not saved. What is saved for the current tree is an [incremental build log](../logs/postmove-build.log) (`lake build` of the default target, 10,324 Lake jobs, exit 0, in which only `Connes.GapFormal.Questions` and `Connes.GapFormal.Headlines` were recompiled after a comment-only change) and the [output of all six check files and both scripts](../logs/postmove-checks.log) (all exit 0; 42 axiom reports, 41 of them `[propext, Classical.choice, Quot.sound]` and one `[propext, Quot.sound]`; every line printed by the six check files and `double_check.py` also occurs in the earlier check log below; three count lines of `check_tree.py` differ because the tree is smaller).

**Earlier logs.** [Build](../logs/golf-fresh-build.log), [checks](../logs/golf-fresh-checks.log) and [Deprecated](../logs/golf-fresh-deprecated.log) are from the fresh clone of `f844208`. The build log has no `sorry` warning and no error. The check log prints 196 axiom reports (it covers the 87 further `Fjord` games that have since moved to `Deprecated/CheckFrontierAll.lean`): 195 are `[propext, Classical.choice, Quot.sound]` and one is `[propext, Quot.sound]`. Earlier logs, of earlier layouts of the same statements: [port-lower.log](../logs/port-lower.log), [lowerbd-fresh-clone.log](../logs/lowerbd-fresh-clone.log), [port-questions.log](../logs/port-questions.log), [port-gapformal.log](../logs/port-gapformal.log), [phase3-fresh-build.log](../logs/phase3-fresh-build.log), [phase3-fresh-check.log](../logs/phase3-fresh-check.log), [phase3-fresh-tradeoff.log](../logs/phase3-fresh-tradeoff.log).

**Further checks.**

```sh
lake env lean -j1 -s 65536 --run tools/analysis/Replay.lean
python3 -B tools/analysis/compare_matrixkit.py
```

The first replays the declarations reachable from the root theorems through Lean's kernel in a fresh environment that imports only Mathlib ([saved log](../logs/phase3-replay.log), of an earlier set of roots). The second [compares](../logs/phase3-matrixkit.log) printed signatures of the support library with their earlier versions and needs the Git history including `a25633d`. See [tools/analysis/README.md](../tools/analysis/README.md) for the scope of these checks, and [GOLF.md](GOLF.md) for how the build was reduced from 4,457 modules.

The game proofs have no input files. The comparison with `data/double_table.txt` and the Python reconstruction (`data/double_check.py`, which matches all nine weights and 6,735 winning entries out of 31,842 tuples) are executable tests of the printed table, not part of any proof.
