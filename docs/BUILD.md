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
| Lower bounds (`LowerBd.*`; the figures are without `Connes.LowerBd.Support`, added later) | `Connes.LowerBd.Bits`, `Connes.LowerBd.Support` | 1 min 5 s | 5.8 GB | `CheckLowerBd.lean` | 16 s | 5.5 GB |
| Main 3 × 3 game D (`Double.First.closed`) | `Connes.DoubleGames` | 14 min 49 s | 6.8 GB | `Check.lean` (also needs game C) | | |
| Game C (`Clip57.separation`) | `Connes.Clip57` | 9 min 35 s | 7.1 GB | `Check.lean` (also needs game D) | | |
| Games D and C together | `Connes.Clip57 Connes.DoubleGames` | 17 min (9 min 35 s + 7 min 24 s) | 7.1 GB | `Check.lean` | 22 s | 5.9 GB |
| `GapFormal.questions31` | `Connes.GapFormal.Questions` | 37 min 56 s | 9.5 GB | `CheckQuestions.lean` | 9 s | 6.0 GB |
| `GapFormal.scale_price` | `Connes.GapFormal.ScalePrice` | 45 min 35 s | 9.4 GB | | | |
| `GapFormal.HalfGap.half_gap_bytes` | `Connes.HalfGap.Main` | 63 min 4 s | 9.5 GB | `CheckHalfGap.lean` | 10 s | 6.5 GB |
| `scale_price` with the other GapFormal headlines | `Connes.GapFormal.Headlines` | 46 min 58 s | 9.5 GB | `CheckGapFormal.lean` | 32 s | 6.3 GB |
| The I₃₃₂₂ inequality (`I3322.main`) | `Connes.I3322.Main` | about 2 min (see below) | 1.9 GB | `CheckI3322.lean` | 9 s | 0.9 GB |
| Everything in the default build | (none: `lake build`) | about 73 min | up to 29.3 GB | all `Check*.lean` | | |

How these were measured (December 2026, Apple silicon Mac Pro, Lean run with `LEAN_NUM_THREADS=8`):

* Each group row was built in its own fresh worktree or clone, after `lake exe cache get` and with nothing else of this repo built.
* Times are wall-clock times.
* Peaks for the group rows are the largest resident set of any single process, as reported by `/usr/bin/time -l`. Lake runs several Lean processes at once, so the machine's total can be higher. The largest total over the six group builds other than `Connes.HalfGap.Main`, run one after another, was 14.5 GB.
* The last row is the full build described in the next section; its peak is the total of all processes.
* The I₃₃₂₂ row was not measured in a fresh worktree. It is the time to build the group's own 11 modules at two threads, with the 13 other modules of this repo that it imports already built. Its peaks are totals over all processes.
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
lake env lean -j1 -s 65536 CheckAttain.lean
lake env lean -j1 -s 65536 CheckI3322.lean
python3 -B data/double_check.py
python3 -B tools/analysis/check_tree.py --logs logs
```

What each check file prints (statements and axiom dependencies; `Clip57.sizes` has its axioms printed but not its statement, and auxiliary lemmas such as `LowerBd.ternary_gap` and `LowerBd.local_products` are not printed):

| File | Theorems |
|---|---|
| `Check.lean` | Games D and C: `Double.First.closed`, `Double.First.uniform`, `Binary.necessary`, `Clip57.separation`, `Clip57.sizes`; the definitions of the values; a byte-for-byte comparison of the evaluated game D with `data/double_table.txt` |
| `CheckTradeoff.lean` | The seven `Tradeoff.….closed` theorems, with the evaluated sizes and counts of their tables |
| `CheckFrontier.lean` | The ten `Phase3Gap.Fjord` theorems (`paper` for game D at exponent 302, the seven further tables, `nacre` and `silicaBalanced`), with a comparison of the evaluated tables with `data/frontier` |
| `CheckLowerBd.lean` | The `LowerBd` theorems |
| `CheckQuestions.lean` | `GapFormal.questions31` |
| `CheckGapFormal.lean` | `GapFormal.scale_price`, `scale_price_bytes`, `correlated_power` |
| `CheckHalfGap.lean` | `GapFormal.HalfGap.half_gap_bytes`, restated with the message lengths written out |
| `CheckAttain.lean` | `Attain.perfect_realization` and its statements for games D and C, `questions31Game`, `scalePriceGame` and the 566,382-byte game |
| `CheckI3322.lean` | `I3322.main` and `I3322.not_isClosed_q`, restated with the functional written out |

`lake build` builds the `Connes` library and what it imports: 2,549 modules (2,413 in `Connes`, 101 in `third_party/gao-yu-zhi`, 15 in `Support`, 20 of the 21 in `LeanMipstar`), as counted by `check_tree.py`. It does not build [Deprecated](../Deprecated/README.md) (1,569 files of superseded or unused material), which builds on request with `lake build Deprecated`.

**Cost.** Allow about an hour and a quarter and 32 GB of memory at eight threads. The last full measurement is of a fresh clone of revision `02bd899` with the downloaded Mathlib cache and `LEAN_NUM_THREADS=8`. All steps exited 0.

| Step | Wall time | Largest single process |
|---|---:|---:|
| `lake build Connes.HalfGap.Main` | 63 min 4 s | 9.5 GB |
| `lake build`, completing the default target | 10 min 2 s | 10.1 GB |
| `lake build Deprecated`, after the above | 34 min 50 s | 13.0 GB |

The peak memory of all processes together over the whole run, including the checks and `Deprecated`, was 29.3 GB. Fewer threads should need less memory and more time; that was not measured.

The logs are the [build](../logs/halfgap-fresh-build.log), the [seven check files and both scripts](../logs/halfgap-fresh-checks.log), and [Deprecated](../logs/halfgap-fresh-deprecated.log). The build log has no `sorry` warning and no error. The check log has 49 axiom reports: 47 are `[propext, Classical.choice, Quot.sound]`, one is `[propext, Quot.sound]` and one is `[propext]`. The tree of these logs did not yet have `Connes/Attain` (two short modules, which also bring six modules of `LeanMipstar/NPA` into the default build); an [incremental build and all checks](../logs/attain-checks.log) cover them. `Connes/I3322` (11 modules) was added later still; its [build and check](../logs/i3322-checks.log) are logged separately.

`nacre` and `silicaBalanced` (105 modules moved back from `Deprecated`) were added after that; their [build and checks](../logs/small-answers.log) were incremental, and `lake build Deprecated` was rerun then too. `Connes/LowerBd/Support.lean` was added last; its [build and check](../logs/support-size.log) (abridged) were incremental.

**Earlier logs.** Of the tree before `Connes/HalfGap` was added: an [incremental build](../logs/postmove-build.log) and [its checks](../logs/postmove-checks.log). [Build](../logs/golf-fresh-build.log), [checks](../logs/golf-fresh-checks.log) and [Deprecated](../logs/golf-fresh-deprecated.log) are from the fresh clone of `f844208`. The build log has no `sorry` warning and no error. The check log prints 196 axiom reports (it covers the 87 further `Fjord` games that have since moved to `Deprecated/CheckFrontierAll.lean`): 195 are `[propext, Classical.choice, Quot.sound]` and one is `[propext, Quot.sound]`. Earlier logs, of earlier layouts of the same statements: [port-lower.log](../logs/port-lower.log), [lowerbd-fresh-clone.log](../logs/lowerbd-fresh-clone.log), [port-questions.log](../logs/port-questions.log), [port-gapformal.log](../logs/port-gapformal.log), [phase3-fresh-build.log](../logs/phase3-fresh-build.log), [phase3-fresh-check.log](../logs/phase3-fresh-check.log), [phase3-fresh-tradeoff.log](../logs/phase3-fresh-tradeoff.log).

**Further checks.**

```sh
lake env lean -j1 -s 65536 --run tools/analysis/Replay.lean
python3 -B tools/analysis/compare_matrixkit.py
```

The first replays the declarations reachable from the root theorems through Lean's kernel in a fresh environment that imports only Mathlib ([saved log](../logs/phase3-replay.log), of an earlier set of roots). The second [compares](../logs/phase3-matrixkit.log) printed signatures of the support library with their earlier versions and needs the Git history including `a25633d`. See [tools/analysis/README.md](../tools/analysis/README.md) for the scope of these checks, and [GOLF.md](GOLF.md) for how the build was reduced from 4,457 modules.

The game proofs have no input files. The comparison with `data/double_table.txt` and the Python reconstruction (`data/double_check.py`, which matches all nine weights and 6,735 winning entries out of 31,842 tuples) are executable tests of the printed table, not part of any proof.
