# Code Golf Report — `agy` (`Connes/LowerBd/**`)

- **Branch**: `golf/agy` (branched from `main` at `4685e96`)
- **Scope**: `Connes/LowerBd/**` and `CheckLowerBd.lean` (build target: `Connes.LowerBd.Bits`)
- **Headlines verified**: `three_needs_four`, `binary_needs_six`, `three_two_six`, `small_answers_questions`, `total_size`, `total_bits`, `fixed_bits` (all token-identical; `CheckLowerBd.lean` untouched; axioms strictly `{propext, Classical.choice, Quot.sound}`).

## Before / After Summary

| Metric | Before (`4685e96`) | After (`c6ab4f4`) | Change |
|---|---:|---:|---:|
| Modules in `Connes/LowerBd/**` | 28 | 5 | **-23 (-82.1%)** |
| Lines in `Connes/LowerBd/**` | 6,952 | 1,904 | **-5,048 (-72.6%)** |
| Bytes in `Connes/LowerBd/**` | 413,969 | 132,224 | **-281,745 (-68.1%)** |
| Modules in full local closure of `Connes.LowerBd.Bits` | 30 | 7 | **-23 (-76.7%)** |
| Lines in full local closure of `Connes.LowerBd.Bits` | 7,575 | 2,527 | **-5,048 (-66.6%)** |
| Bytes in full local closure of `Connes.LowerBd.Bits` | 442,232 | 160,487 | **-281,745 (-63.7%)** |
| Fresh `lake build Connes.LowerBd.Bits` (3 cores, Mathlib cached) | 3m37s (217s) | 1m28s (88s) | **-129s (2.47× faster)** |
| `lake env lean -j1 -s 65536 CheckLowerBd.lean` | 18s | 18s | 0s |
| Total fresh build + check (3 cores) | 3m55s (235s) | 1m46s (106s) | **-129s (2.22× faster)** |

### Notes on Measurements
- **Full local closure** includes the two out-of-scope upstream modules imported by `Connes.LowerBd.Bits`: `LeanMipstar/Game/Defs.lean` (216 lines, 10,114 bytes) and `LeanMipstar/Game/Basic.lean` (407 lines, 18,149 bytes). `CheckLowerBd.lean` (50 lines, 1,922 bytes) is unchanged (`git diff 4685e96 -- CheckLowerBd.lean` is empty).
- **Before build timing**: recorded in `logs/port-lower.log` (`heavy` 12 GB, 3 cores, `LEAN_NUM_THREADS=3`, fresh project artifacts, pinned Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365` cached): `18:31:37` → `18:35:14` (3m37s build) → `18:35:32` (18s check, 3m55s total).
- **After build timing**: measured on a clean fresh clone of branch `golf/agy` (`/tmp/connes-golf-agy-verify`, zero `.lake/build`, pinned `.lake/packages` copied locally) under the exact same `heavy` declaration (`--mem 12G --cpus 3`, `LEAN_NUM_THREADS=3`): `01:25:49` → `01:27:17` (1m28s build) → `01:27:35` (18s check, 1m46s total; peak memory 7.5 GB, 1.4 cores avg). Note this ran on a heavily loaded host (~18/20 cores occupied by other jobs); on an idle machine the parallel zero-import certificate checks (`FiveData` + `FiveCert0` + `FiveCert1` + `FiveCert`) overlap with `LeanMipstar.Game.{Defs,Basic}`.

### Final Modules in `Connes/LowerBd/`
| File | Lines | Bytes | Imports | Role |
|---|---:|---:|---|---|
| `FiveData.lean` | 372 | 34,704 | *(none)* | Zero-Mathlib-import `Sym`, base-6 word codec, prefix tree, grouped 5-question SOS certificate, and 2 half-targets |
| `FiveCert0.lean` | 7 | 229 | `FiveData` | Kernel check of first Gram half (`half0_ok`, parallelizable) |
| `FiveCert1.lean` | 7 | 229 | `FiveData` | Kernel check of second Gram half (`half1_ok`, parallelizable) |
| `FiveCert.lean` | 15 | 826 | `FiveData` | Kernel check of final cap (`-35546`), relation oddness/weight (`639375844`), and length bounds |
| `Bits.lean` | 1,503 | 96,236 | `LeanMipstar.Game.Basic`, `FiveCert{0,1,}` | All mathematical proofs (forms, 3-row/pair/solo/ternary bounds, 5-question dilation & certificate soundness, communication bounds) |

## Commit History (`4685e96..HEAD`)

1. **`a666d3a` — Remove dead 4-question modules (Signs, Moments, Detector, FourBound, Four) and unused lemmas** (-714 net lines)
   - Deleted 5 completely dead modules (`Signs.lean`, `Moments.lean`, `Detector.lean`, `FourBound.lean`, `Four.lean`) whose 4-question binary exclusion was strictly subsumed by the 5-question exclusion.
   - Moved the 4 helpers still needed (`blocked_list`, `Ledger.reply_cost`, `cover_fin`, `pad`) into `Rows.lean`.
   - Removed unused declarations from `Square.lean`, `Three.lean`, `Cover.lean`, `Rows.lean`, and `Games.lean`.
2. **`3e03dd1` — Replace FiveTrees/FiveBlocks/FiveTable with compact parallel zero-import certificate** (-2,594 net lines)
   - Deleted `FiveTrees.lean` (3,069 lines, 255 KB, 109–118s build bottleneck), `FiveBlocks.lean` (127 lines), and `FiveTable.lean` (131 lines).
   - Replaced the 255 KB pre-expanded tree certificate with a symmetry-grouped, coordinate-descent-optimized integer SOS certificate (95 column groups, 141 relation groups; `max |V| = 4000`, `cap = -35546`, `weight = 639375844`, ratio `17987.3 < 18000`) verified directly by `decide +kernel` across 3 zero-Mathlib-import modules (`FiveCert0`, `FiveCert1`, `FiveCert`) that build in parallel with `LeanMipstar.Game.{Defs,Basic}`.
   - Adjusted the approximation threshold in `FiveExperiment`/`Five` (`1/50000` and `200001`, yielding `1 ≤ 200000000000 * L`) to accommodate the slightly larger ratio `18000` (was `1800`).
3. **`17013aa` — Eliminate kernel reduction in depth_half0/1 and golf FiveCheck (-380 lines, -2.1 GB RAM)**
   - Fixed a Lean 4 kernel `is_def_eq_offset` trap where proving `depth half0Table ≤ 9` and `depth half1Table ≤ 9` triggered full kernel evaluation of `half0Table` and `half1Table` (~30s and 3.1 GB RAM); isolating behind `depth_norm_merge` dropped `FiveCheck` to < 1s and 1.0 GB peak.
   - Replaced 125 `decide` calls on `Equiv.Perm (Fin 5)` in `mkPerm_spec` with an algebraic swap proof, fixed quadratic `split_ifs` in `ren1_len`, and replaced manual `Finset.sum_insert` with `Fin.sum_univ_five`.
4. **`8a5b299` — Consolidate 18 Mathlib-importing LowerBd modules into Connes/LowerBd/Bits.lean** (-1,111 net lines)
   - Merged `Forms`, `Square`, `Three`, `Cover`, `Games`, `Rows`, `Ternary`, `Pair`, `Viable`, `FiveWords`, `FiveForm`, `FiveSigns`, `FiveCosets`, `FiveDilation`, `FiveCheck`, `FiveExperiment`, `Five`, and `Bits` into a single `Connes/LowerBd/Bits.lean`, eliminating 17 separate ~6s Mathlib olean startup costs (~100s CPU).
   - Removed dead helpers (`sq_two`, `cond_add`), unified `ThreeRows`/`blocked_three`/`cover_three` into `blocked_list` + `cover_fin`, and removed empty-alphabet dead branches in `five_winner_side` (already ruled out by `inhabited_of_perfect`).
5. **`4814fe0` — Eliminate Labels/pad/groupSum layer via solo_winner and replace depth with inductive Bounded (-310 lines)**
   - Observed that `Labels`/`pad`/`groupSum`/`group_total` were only used to pad `Fin n` (`n ≤ 2`) to `Fin 2` in `five_winner_side`; handling `n ≤ 1` directly via `solo_winner` eliminated the entire fiber-grouping layer (~80 lines).
   - Replaced `depth : Table → ℕ` and its `max5_of`/`le_max5` arithmetic with a 3-line `inductive Bounded : Table → ℕ → Prop` predicate (which also structurally prevents `whnf` from unfolding `half0Table`/`half1Table`).
6. **`c6ab4f4` — Compact FiveData.lean formatting (-239 lines)**
   - Packed the data lists (`colGroups`, `relGroups`, `target0`, `target1`) and tightened function formatting in `FiveData.lean` without altering any definitions or values.

## Left in Place & Out-of-Scope Notes

- **Kept for documentation compatibility**: `MIPStar.LowerBd.local_products` (used directly by `total_size` and cited in `README.md`) and `MIPStar.LowerBd.ternary_gap` (12 lines; cited in `README.md` as an extra quantitative bound not among the 7 checked headlines; could be deleted if only the 7 checked headlines are needed).
- **Out-of-scope files not modified**:
  - `LeanMipstar/Game/Basic.lean` emits 9 `linter.unusedSectionVars` warnings during builds; left untouched because it is outside scope.
  - `PORT.md` and `README.md` still contain prose links to `Connes/LowerBd/FiveTrees.lean`, `Ternary.lean`, and `Five.lean`; left untouched because they are outside scope. All 7 headline theorems remain in `namespace MIPStar.LowerBd` and are exported by `Connes.LowerBd.Bits`.
- **Forbidden-construct check**: verified zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `opaque`, `extern`, `sorryAx`, `trustCompiler`, or `debug.skipKernelTC` in `Connes/LowerBd/**` and `CheckLowerBd.lean`.

## Final `CheckLowerBd.lean` Output (Fresh-Clone Build)

```text
LowerBd.three_needs_four : ∀ (C : CGame), C.coValue = 1 → C.qValue < 1 → (C.nX ≤ 3 → 4 ≤ C.nA) ∧ (C.nY ≤ 3 → 4 ≤ C.nB)
LowerBd.binary_needs_six : ∀ (C : CGame), C.coValue = 1 → C.qValue < 1 → (C.nA ≤ 2 → 6 ≤ C.nX) ∧ (C.nB ≤ 2 → 6 ≤ C.nY)
LowerBd.three_two_six : ∀ (C : CGame), C.coValue = 1 → C.qValue < 1 → C.nA ≤ 3 → C.nB ≤ 2 → 4 ≤ C.nX ∧ 6 ≤ C.nY
LowerBd.small_answers_questions : ∀ (C : CGame),
  C.coValue = 1 → C.qValue < 1 → C.nA ≤ 3 → C.nB ≤ 3 → 4 ≤ C.nX ∧ 4 ≤ C.nY
LowerBd.total_size : ∀ (C : CGame), C.coValue = 1 → C.qValue < 1 → 144 ≤ C.nX * C.nY * C.nA * C.nB
LowerBd.total_bits : ∀ (C : CGame),
  C.coValue = 1 →
    C.qValue < 1 → Real.logb 2 144 ≤ Real.logb 2 ↑C.nX + Real.logb 2 ↑C.nY + Real.logb 2 ↑C.nA + Real.logb 2 ↑C.nB
LowerBd.fixed_bits : ∀ (C : CGame),
  C.coValue = 1 → C.qValue < 1 → 8 ≤ Nat.clog 2 C.nX + Nat.clog 2 C.nY + Nat.clog 2 C.nA + Nat.clog 2 C.nB
'MIPStar.LowerBd.three_needs_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'MIPStar.LowerBd.binary_needs_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'MIPStar.LowerBd.three_two_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'MIPStar.LowerBd.small_answers_questions' depends on axioms: [propext, Classical.choice, Quot.sound]
'MIPStar.LowerBd.total_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'MIPStar.LowerBd.total_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'MIPStar.LowerBd.fixed_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
```
