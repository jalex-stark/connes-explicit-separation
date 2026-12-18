> **Port in progress.** This branch targets Lean 4.35.0-rc3 with a direct
> dependency on the Gao–Yu–Zhi formalization. The text below records the
> pre-port state. Build evidence for this branch is pending. No submission
> has been made. The author, responsible maintainer and licence remain open.

# Explicit small games separating commuting from finite-dimensional quantum correlations

**Draft. AI-written. Not peer reviewed. No human has checked the mathematics. Read the status table before relying on anything here.**

This repository holds a draft paper and the Lean 4 formalization behind it. The companion theorem (game `C` below) builds from a fresh clone with `lake build`. The paper's main theorem (game `D`) does not build from this repository yet.

## The claim, and how it compares

Two explicit two-player nonlocal games, each with commuting-operator value exactly 1 and a proved upper bound on the value over all finite-dimensional tensor-product strategies:

| | Questions | Answers | Finite-dimensional value | Status of the Lean proof |
|---|---|---|---|---|
| Companion game `C` | 150 × 86 | 3 × 2 | ≤ 1 − 2^−1235 | **Independently audited (by an AI) before its third-party code was reduced; the reduced proof published here rebuilds from a fresh clone.** |
| Main game `D` | 3 × 3, uniform | 61 × 58 | ≤ 1 − 2^−590 | **Checked by the AI that wrote it; rebuilt once by a second AI from private sources. Not audited. Not rebuildable from this repository.** |

Either is an explicit witness that C_qa ≠ C_qc. The comparison below is in the same quantity and the same model throughout (commuting value 1; bound on the supremum over finite-dimensional strategies, equivalently over C_qa).

- **Ji, Natarajan, Vidick, Wright, Yuen** (MIP* = RE, arXiv:2001.04383) proved the separation first, with a constant gap (value ≤ 1/2), by a game that is not explicit in any practical sense.
- **Gao, Yu, Zhi** (arXiv:2610.10248) gave the smallest previous explicit game with a stated gap that we know of: a binary linear system game with 1,417,152 × 1,889,684 questions, 8 × 2 answers and 1 − ω_q ≥ 2^−2^50003, formalized in Lean by them. The audited game `C` has fewer questions (150 × 86), smaller answer sets (3 × 2) and a gap exponent of 1,235 in place of 2^50003. The unaudited game `D` has 3 × 3 questions, which its Lean theorem says is minimal on each side, and exponent 590, but larger answer sets (61 × 58).
- **Gao, Yu, Zhi** (arXiv:2612.09484) separate synchronous correlations with 8 questions and 2 answers and prove equality at 4 questions. That is not a perfect game and has no numerical gap; it covers a regime (synchronous, two answers) that our games do not.
- **Wang, Zhi** (arXiv:2610.01536) give a degree-72 polynomial in six variables whose trace is ≥ 3/4 on matrices and −1 in a group von Neumann algebra, with approximation threshold 2^−2^55226. It is a statement about traces, not a game.
- **Coladangelo, Stark** (arXiv:1804.05116) separated C_q from C_qs with question sets of sizes 4 and 5 and three answers. That is a different, lower level of the hierarchy.

What the earlier work has and this does not: a constant gap and the complexity-theoretic theorem (Ji et al.); the exact classical value and the rigid binary-linear-system form (Gao–Yu–Zhi); the synchronous case; the polynomial form. Our gaps are tiny. The group behind our games is a variant of the ones in those papers, the key analytic input of the prose argument is a theorem of Alekseev, Liu and Thom (arXiv:2609.37761), and part of the Lean development is Gao, Yu and Zhi's code, ported (see `third_party/gao-yu-zhi/`).

## Who wrote it

The construction, the Lean proofs of both games and the first draft of the paper were written by an AI agent (OpenAI Codex, GPT-6.3, called "Astra" in the notes). A second AI (Anthropic's Claude) directed the work, audited and rebuilt the formal proofs as described below, reviewed the draft and wrote the LaTeX. A third AI agent reduced the third-party code that game `C` depends on. A human commissioned and supervises the project. No human has yet checked the mathematics or the Lean statements.

## Status of each result

| Result | Lean name | Status |
|---|---|---|
| Game `C`: `coValue = 1`, `qValue ≤ 1 − (1/2)^1235`; sizes 150 × 86 and 3 × 2; 424 weights, all one; 1,546 winning tuples | `MIPStar.Connes.Clip57.separation`, `Clip57.sizes` | **Kernel-checked, independently audited, rebuildable here.** A reviewer other than the authoring agent rebuilt its whole import closure from source, confirmed that the statement uses the definitions of `qValue` and `coValue` in `LeanMipstar/Game/Defs.lean` with no shadowing, and printed its axioms: `propext`, `Classical.choice`, `Quot.sound`. The reviewer was an AI. The third-party part of the proof was afterwards cut from 369 modules to 89 (plus an 11-module support library) by another AI; the statement and definitions were not touched. The resulting 588 modules, with one generated interface module, are what is here, and they were rebuilt from a fresh clone of this repository: see "Rebuilding". |
| Game `D`: valid game, 3 × 3 questions, 61 × 58 answers, nine weights of one, `coValue = 1`, `qValue ≤ 1 − (1/2)^590`, question counts minimal | `MIPStar.Connes.Double.First.closed` | **Checked in Lean by the authoring agent; rebuilt once by a second AI; not audited; not in this repository's build.** On 18 December 2026 the second AI rebuilt it from source in a clean directory, from a copy of the private sources with unused declarations removed, and printed the statement, the sizes and the same three axioms (`logs/double-rebuild-check.log`). That tree uses an older and larger port of the third-party code than the one published here, so nobody else can repeat the rebuild yet. The cited source files are under `unbuilt/` for reading. |
| Finite obstruction at tolerance 2^−206 used by `D`; no perfect commuting separation with two questions for either player | `MIPStar.Connes.Hinge.Flux.no`, `MIPStar.Connes.Binary.necessary` | As for `D`: axioms printed in the same rebuild. |
| Seven further games between the two extremes, for example 17 × 12 questions, 16 × 16 answers, gap 2^−492; and 3 × 3 questions, 58 × 55 answers, gap 2^−620 (paper, Appendix B) | `MIPStar.Connes.Tradeoff.*.closed` | **Lean-checked by the AI agents that wrote them; not independently audited.** A second AI session printed their axioms (the standard three). All rest on an obstruction `Skew.no` (tolerance 2^−196) with the same status. Sources under `unbuilt/tradeoff/`, for reading; not built here. |
| Side results cited in the paper but not used by either theorem (internality, normalization, tuple count) | files in `unbuilt/` | Compiled by the authoring agent only. Not built here. |
| Prose proofs in the paper (cartoon, limiting argument, single-cut argument) | none | Paper only. No formal counterpart. |

Every check so far was made by an AI system.

## Contents

| Path | What |
|---|---|
| `paper/PAPER.md`, `paper/paper.tex` | The paper. **The LaTeX has not been compiled** (no TeX engine was available where it was written), so there is no PDF yet. `paper.tex` is generated from `PAPER.md` by `tools/md2tex.py` and passes only the engine-free check `tools/lint_tex.py`. |
| `Connes/` | Our Lean development for game `C`: 481 modules. |
| `LeanMipstar/` | 7 modules from the surrounding project: the definitions of games and of the two values (`Game/Defs.lean`), and supporting lemmas. `Game/Defs.lean` is what gives the theorems their meaning; read it first. |
| `third_party/gao-yu-zhi/` | 89 modules ported from Gao, Yu and Zhi's formalization, an 11-module library derived from it, and the one interface module through which `Connes` uses them. **Not ours, and unlicensed upstream**; see the README there. |
| `Check.lean` | Prints the statement of `Clip57.separation`, its axioms, the definitions of the two values and the sizes of the game. |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Lean v4.28.0, Mathlib v4.28.0 at commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. |
| `logs/` | Logs of the fresh-clone build and of the second rebuild of `D`, and the authoring agent's earlier logs. |
| `unbuilt/` | Lean files the paper cites that are outside the build: the proof of `D`, side results, and the games of Appendix B. For reading only. |
| `REVIEW.md` | Every change made to the agent's draft, and every remaining doubt. |
| `PALOMAR.md` | Requirements of the Palomar Registry of Lean-verified mathematics, and what is still missing. |
| `SUBMISSION.md` | Journal and conference options. Nothing has been submitted anywhere. |
| `data/` | The table of game `D` (`double_table.txt`), the 41 × 41 test table, the word list, the sum-of-squares certificate, and Python checks written by the authoring agent. |
| `notes/` | The agent's derivation notes cited by the paper, and its unedited draft. Links inside them refer to the private layout and do not resolve here. |
| `tools/` | The scripts that produced the paper from the draft and the Lean tree from the working development. |

## Rebuilding

Requirements: `elan`, and about 6 GB of memory per build thread.

```sh
git clone https://github.com/jalex-stark/connes-explicit-separation
cd connes-explicit-separation
lake exe cache get      # Mathlib build products
lake build              # 589 project modules
lake env lean Check.lean
```

Expected output of the last command is in `logs/fresh-clone-check.log`: axioms `[propext, Classical.choice, Quot.sound]` for `Clip57.separation`; sizes `(150, 86, 3, 2)`; and `(424, 424, 1546)` for the number of weighted question pairs, the sum of the weights, and the number of winning tuples.

This was run on 18 December 2026 from a fresh clone of commit `251492edfa58129178f16cfa56a86ed89da6f0bd`, on one core: 62 minutes, peak memory 4 GB, `Build completed successfully`, and the output above (`logs/fresh-clone-build.log`, `logs/fresh-clone-check.log`). Later commits change only documentation and logs. One difference from the commands above: the Mathlib sources and build products at the pinned revision were copied from a local checkout instead of being fetched with `lake exe cache get`, so that step itself was not exercised. The run was made by an AI on the author's machine, not by an outside party.

## How this tree relates to the working development

The proofs were written inside a larger private project whose files import much more than the theorem uses. The public tree was cut out mechanically: the modules in the import closure of the theorem were copied and renamed, and their import lines were rewritten. Relative to the private branch on which the third-party code had already been reduced, no declaration was edited; only import lines and comments changed. `tools/analysis/README.md` describes the method. The build from a fresh clone is the evidence that nothing needed was lost.

The original audit of game `C` (17 December 2026) was of the closure before the third-party code was reduced, 865 modules, in the private project. The log of that run was not kept; the fresh-clone build here is the surviving record of a clean rebuild, and it is of the reduced and renamed tree, not of the tree that was audited.

## Known gaps

See `REVIEW.md` for the full list. The main ones:

1. No human has read the Lean statements against the paper, or checked the paper's mathematics.
2. The paper's main theorem (game `D`) cannot be rebuilt from this repository. Its proof has to be moved onto the reduced third-party code first.
3. The numerical gaps rest on quantitative lemmas that exist only in Lean; the paper describes but does not prove them.
4. The third-party code has no licence. Its port to this Lean version, its reduction to 89 modules and the support library derived from it were all made by AI agents, and nobody has compared the result with upstream statement by statement.
5. The LaTeX has not been compiled.
6. The prose proof of the qualitative gap quotes a 2026 preprint (Alekseev–Liu–Thom) for its key analytic input.
7. The original audit note records one open item in its own words: "The finite-quotient sanity check (marked element sent to −1) is unresolved."

## Licence

See `LICENSE`. No licence has been chosen yet for our part. The third-party directory is not ours to license.
