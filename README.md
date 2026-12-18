# An explicit three-question game separating commuting from finite-dimensional quantum correlations

**Draft. AI-written. Not peer reviewed. One of the two headline results has not been independently audited. Read the status table before relying on anything here.**

This repository holds a draft paper and the Lean 4 formalization behind it.

- **Who wrote it.** The construction, all Lean proofs and the first draft of the paper were written by an AI agent (OpenAI Codex, GPT-6.3, called "Astra" in the notes). A second AI (Anthropic's Claude) directed the work, audited part of it, reviewed the draft and wrote the LaTeX. A human commissioned and supervises the project. No human has yet checked the mathematics line by line.
- **What it claims.** A two-player nonlocal game with 3 questions per player, asked uniformly, and 61 × 58 answers, with commuting-operator value 1 and finite-dimensional (tensor-product) value at most 1 − 2^−590. A companion game with 150 × 86 questions and 3 × 2 answers has the same property with gap 2^−1235. Either one is an explicit witness that C_qa ≠ C_qc, the separation first proved by Ji, Natarajan, Vidick, Wright and Yuen (MIP* = RE). The group behind the games is a variant of recent constructions by Alekseev–Liu–Thom, Gao–Yu–Zhi and Wang–Zhi; see the paper, Appendix A.3.

## Status of each result

| Result | Lean name | Status |
|---|---|---|
| Companion game: 150 × 86 questions, 3 × 2 answers (`Clip57.sizes`); `coValue = 1`, `qValue ≤ 1 − (1/2)^1235`. The audit also evaluated the game: 424 weights, all one, and 1,546 winning tuples. | `MIPStar.Connes.Clip57.separation` | **Kernel-checked and independently audited.** All 865 modules of its import closure were rebuilt from source in a clean directory by a reviewer other than the authoring agent; the statement was confirmed to use the trusted-base definitions of `qValue` and `coValue` with no shadowing; axioms are `propext`, `Classical.choice`, `Quot.sound`. The reviewer was an AI system. The rebuild's log was later overwritten by an unrelated job, so only the job record (exit 0) and the source checksums survive; the rebuild should be repeated. |
| Main theorem: 3 × 3 questions, 61 × 58 answers; `coValue = 1`, `qValue ≤ 1 − (1/2)^590`; question counts minimal | `MIPStar.Connes.Double.First.closed` | **Checked in Lean by the authoring agent only.** Its log reports the same three axioms. Not independently rebuilt, statement not independently compared with the prose. Its import closure (2,742 modules plus parts of a separate base project) is **not** buildable from this repository. |
| Finite obstruction at tolerance 2^−206 used by the main theorem | `MIPStar.Connes.Hinge.Flux.no` | Authoring agent only. |
| No perfect commuting separation with two questions for either player | `MIPStar.Connes.Binary.necessary` | Authoring agent only. |
| Other games mentioned in the working notes (four-question and other variants, gaps around 2^−572 to 2^−577) | various | Authoring agent only. Not claimed in the paper. |
| Prose proofs in the paper (cartoon, limiting argument, single-cut argument) | none | Paper only. No formal counterpart. |

The audit of the companion theorem was performed by an AI reviewer. No human has audited any of it.

## Contents

| Path | What |
|---|---|
| `paper/PAPER.md` | The paper, reviewed version. |
| `paper/paper.tex` | LaTeX version. **Not yet compiled**: no TeX engine was available where it was written. Generated from `PAPER.md` by `tools/md2tex.py` and checked with `tools/lint_tex.py`. |
| `REVIEW.md` | Every change made to the agent's draft, and every remaining doubt. |
| `SUBMISSION.md` | Venue research and a submission plan. Nothing has been submitted anywhere. |
| `lean/` | The audited closure of `Clip57.separation`, less the withheld files: 479 of its 865 modules under `lean/scratch/connes/`, and the 4 trusted-base modules under `lean/LeanMipstar/` that define games and values. Toolchain and Mathlib pins. |
| `lean-unaudited/` | The modules cited in the paper's Appendix A that are outside the audited closure, for reading, and a checksum manifest of the full closure of the main theorem. |
| `data/` | The game table (`double_table.txt`), the 41 × 41 test table, the word list, the sum-of-squares certificate and two Python checks written by the authoring agent. |
| `notes/` | The agent's derivation notes cited by the paper. |
| `logs/` | The agent's own check logs for the main theorem. |

## Some files are withheld

386 of the 865 audited modules are not in this repository:

- the 369 modules of `lean/scratch/connes/AltPort/`, a Lean 4.28 port of analysis files from Gao–Yu–Zhi's public formalization `explicit-linear-system-game-formalization` at commit `714041680d5a7125d0f475d63241e433fce65713`;
- 17 further modules whose headers say they adapt code from that formalization, or which share several lines with it.

That repository carries no license, so these files are not redistributed here. `lean/WITHHELD.sha256` lists them with their checksums, `lean/WITHHELD.md` says how they were chosen, and `notes/AltPort/README.md` describes the port. Other modules here cite and use Gao–Yu–Zhi's theorems; the selection of what to withhold was made mechanically by an AI and is not a legal judgement.

**Consequence: neither theorem can be rebuilt from this public repository alone.** This will be resolved either by permission from the authors or by removing the dependency.

## Reproducing the audited result

Requirements: `elan`, about 6 GB of memory, about 30 minutes on four cores, and the 386 withheld files restored to their places under `lean/scratch/connes/`.

```sh
cd lean
lake exe cache get          # fetch Mathlib v4.28.0 build products
lake build                  # build the four trusted-base modules
lake env python3 rebuild.py # compile the 865 modules in dependency order into ./out
LEAN_PATH="$PWD/out:$(lake env printenv LEAN_PATH)" lake env lean Check.lean
```

Pins: Lean `leanprover/lean4:v4.28.0` (`lean/lean-toolchain`), Mathlib `v4.28.0` at commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365` (`lean/lake-manifest.json`). The module files keep the import prefix `scratch.connes.` under which they were written and audited.

`Check.lean` prints the axioms of `Clip57.separation` and `Clip57.commuting`, the statement, the definitions of the two game values, and the sizes of the game. Expected: axioms `[propext, Classical.choice, Quot.sound]`; sizes `(150, 86, 3, 2)`; `(424, 424, 1546)` for the number of weights, their sum, and the number of winning tuples.

These steps are the audit's procedure moved into this layout. They have **not** been re-run in this layout. In the audit, the module compilation ran as `lean -j1 -s 65536 -o …` per module against the base project's build, which is what `rebuild.py` does.

`lean/AUDITED.sha256` lists every audited source file with its checksum, including the withheld ones. The files present are byte-identical to the audited snapshot.

## Checking the tables without Lean

`data/double_check.py` rebuilds the 3 × 3 game from the rules of the paper (§4.3) and compares it with the Lean export in `logs/DoubleExport.log`. `data/root_check.py` checks the sum-of-squares certificate of §3.5 in exact integer arithmetic. Both were written by the authoring agent and are included as it left them, for inspection. They expect the file layout of the original working directory (and `root_check.py` also checks two further certificates that are not included), so they need small path changes to run here.

## Known gaps

See `REVIEW.md` for the full list. The main ones:

1. The main theorem is not independently audited, and its sources are not packaged for an outside rebuild. The audited theorem cannot be rebuilt from this repository either, because of the withheld files.
2. The numerical gap 2^−590 rests on two quantitative lemmas that exist only in Lean; the paper describes but does not prove them.
3. The LaTeX has not been compiled.
4. The prose proof of the qualitative gap quotes a 2026 preprint (Alekseev–Liu–Thom) for its key analytic input.
5. The audit note records one open item in its own words: "The finite-quotient sanity check (marked element sent to −1) is unresolved."

## License

See `LICENSE`. No license has been chosen yet.
