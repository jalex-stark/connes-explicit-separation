# Building one headline group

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
| Everything in the default build | (none: `lake build`) | about 58 min | 27.7 GB | all `Check*.lean` | | |

How these were measured (December 2026, Apple silicon Mac Pro, Lean run with `LEAN_NUM_THREADS=8`):

* Each group row was built in its own fresh worktree, after `lake exe cache get` and with nothing else of this repo built.
* Times are wall-clock times.
* Peaks for the group rows are the largest resident set of any single process, as reported by `/usr/bin/time -l`. Lake runs several Lean processes at once, so the machine's total can be higher. The largest total over all six group builds, run one after another, was 14.5 GB.
* The last row is the whole-tree peak of a full `lake build`, measured before the non-headline games moved to `Deprecated/`. The default build is smaller now.
* `Check.lean` imports both `Connes.Clip57` and `Connes.DoubleGames`. For games D and C together, the second build reused what the first had built.
