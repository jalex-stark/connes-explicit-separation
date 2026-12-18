# Explicit small games separating commuting from finite-dimensional quantum correlations

**Draft. AI-written. Not peer reviewed. No human has checked the mathematics. See the scope of the checks below.**

This repository holds a draft paper and the Lean 4 formalization behind it. The [main theorem](Connes/DoubleGames.lean), [companion theorem](Connes/Clip57.lean) and [seven Appendix B games](Connes/Tradeoff) all build with `lake build`. The [paper](paper/PAPER.md) states the original exponents. This tree also proves [stronger bounds for the same tables](#what-the-proofs-establish).

## The claim, and how it compares

Two explicit two-player nonlocal games, each with commuting-operator value exactly 1 and a proved upper bound on the value over all finite-dimensional tensor-product strategies:

| | Questions | Answers | Finite-dimensional value | Status of the Lean proof |
|---|---|---|---|---|
| Companion game `C` | 150 × 86 | 3 × 2 | ≤ 1 − 2^−1235 | **Audited by a second AI before dependency reduction. The reduced proof was rebuilt from a fresh clone.** |
| Main game `D` | 3 × 3, uniform | 61 × 58 | ≤ 1 − 2^−590 | **Rebuilt from a fresh clone using the reduced interface. Independent audit remains open.** |

Either is an explicit witness that C_qa ≠ C_qc. The comparison below is in the same quantity and the same model throughout (commuting value 1; bound on the supremum over finite-dimensional strategies, equivalently over C_qa).

- **Ji, Natarajan, Vidick, Wright, Yuen** (MIP* = RE, arXiv:2001.04383) proved the separation first, with a constant gap (value ≤ 1/2), by a game that is not explicit in any practical sense.
- **Gao, Yu, Zhi** (arXiv:2610.10248) gave the smallest previous explicit game with a stated gap that we know of: a binary linear system game with 1,417,152 × 1,889,684 questions, 8 × 2 answers and 1 − ω_q ≥ 2^−2^50003, formalized in Lean by them. The audited game `C` has fewer questions (150 × 86), smaller answer sets (3 × 2) and a gap exponent of 1,235 in place of 2^50003. The unaudited game `D` has 3 × 3 questions, which its Lean theorem says is minimal on each side, and exponent 590, but larger answer sets (61 × 58).
- **Gao, Yu, Zhi** (arXiv:2612.09484) separate synchronous correlations with 8 questions and 2 answers and prove equality at 4 questions. That is not a perfect game and has no numerical gap; it covers a regime (synchronous, two answers) that our games do not.
- **Wang, Zhi** (arXiv:2610.01536) give a degree-72 polynomial in six variables whose trace is ≥ 3/4 on matrices and −1 in a group von Neumann algebra, with approximation threshold 2^−2^55226. It is a statement about traces, not a game.
- **Coladangelo, Stark** (arXiv:1804.05116) separated C_q from C_qs with question sets of sizes 4 and 5 and three answers. That is a different, lower level of the hierarchy.

What the earlier work has and this does not: a constant gap and the complexity-theoretic theorem (Ji et al.); the exact classical value and the rigid binary-linear-system form (Gao–Yu–Zhi); the synchronous case; the polynomial form. Our gaps are tiny. The group behind our games is a variant of the ones in those papers, the key analytic input of the prose argument is a theorem of Alekseev, Liu and Thom (arXiv:2609.37761), and part of the Lean development is Gao, Yu and Zhi's code, ported (see `third_party/gao-yu-zhi/`).

## Who wrote it

An OpenAI Codex agent (GPT-6.3, called “Astra” in the notes) developed the original constructions, Lean proofs and draft. Anthropic's Claude directed the work, audited the earlier companion proof, reviewed the draft and wrote the LaTeX version. Further Codex agents worked on the additional games, the reduced dependency tree, matrix estimates and verification. A human commissioned and supervises the project. **Human review of the mathematics and the Lean statements remains open.**

## What the proofs establish

The names in this section have prefix `MIPStar.Connes.`. Read the [definitions of the values](LeanMipstar/Game/Defs.lean) and [validity](LeanMipstar/Game/Valid.lean) first.

* [Double.First.closed](Connes/DoubleGames.lean#L29) proves [Duo.Result](Connes/DuoComplete.lean#L35) for `Double.First.small` with answer sizes 61 and 58 and exponent 590. This includes validity, the dimensions, nine weights, the two value statements, strict separation and minimality of both question counts. [Double.First.uniform](Connes/DoubleGames.lean#L35) proves that each question pair has weight one. [Hinge.Flux.no](Connes/HingeFlux.lean) supplies the matrix obstruction at tolerance 2⁻²⁰⁶. [Binary.necessary](Connes/Binary/Main.lean) proves the lower bounds on question counts.
* [Clip57.separation](Connes/Clip57.lean) proves the value statements for the companion game. `Clip57.sizes` proves the dimensions and **at most** 424 weights. Executing the definition gives 424 weights summing to 424 and 1,546 winning tuples. An AI reviewer audited this theorem and the definitions it uses before the third-party code was reduced. The original 865-module audit log was not retained. The [earlier build](logs/fresh-clone-build.log) and [check](logs/fresh-clone-check.log) document a subsequent reduced, companion-only build.
* The [Appendix B proofs](Connes/Tradeoff) use [Skew.no](Connes/SkewSwing.lean) at tolerance 2⁻¹⁹⁶. There is also a stronger bound at the same game definitions, using [Carry.no](Connes/CarryGames.lean) at 2⁻¹⁹². See [Carry.paper](Connes/CarryGames.lean) for the main game and [CarryTrade](Connes/CarryTrade.lean) for the other seven.

Each row gives commuting value one and finite-dimensional value at most **1 − 2⁻ᵇ**. The first exponent is the one in the paper. The last two columns give theorem names, with the usual prefix `MIPStar.Connes.`.

| Questions | Answers | Paper b | Carry b | Paper theorem | Stronger theorem |
|---|---|---:|---:|---|---|
| 3 × 3 | 61 × 58 | 590 | 562 | [Double.First.closed](Connes/DoubleGames.lean) | `Carry.paper` |
| 3 × 3 | 58 × 55 | 620 | 612 | [Tradeoff.Shard55.closed](Connes/Tradeoff/Shard55.lean) | `Carry.other` |
| 10 × 10 | 16 × 16 | 591 | 583 | [Tradeoff.Single10.closed](Connes/Tradeoff/Single10.lean) | `Carry.ten` |
| 11 × 11 | 16 × 16 | 541 | 533 | [Tradeoff.Single11.closed](Connes/Tradeoff/Single11.lean) | `Carry.eleven` |
| 13 × 8 | 16 × 16 | 579 | 571 | [Tradeoff.Single13x8.closed](Connes/Tradeoff/Single13x8.lean) | `Carry.thirteen` |
| 14 × 8 | 16 × 16 | 529 | 521 | [Tradeoff.Single14x8.closed](Connes/Tradeoff/Single14x8.lean) | `Carry.fourteen` |
| 17 × 12 | 16 × 16 | 492 | 484 | [Tradeoff.Single17x12.closed](Connes/Tradeoff/Single17x12.lean) | `Carry.seventeen` |
| 13 × 16 | 16 × 8 | 796 | 788 | [Tradeoff.SingleWing.closed](Connes/Tradeoff/SingleWing.lean) | `Carry.singleWing` |

The checks below are mechanical. Independent review of the main game, Appendix B and the stronger bounds remains open.

## Rebuilding

Install `elan` and use a checkout of the revision under review. The toolchain is Lean v4.28.0. The manifest pins Mathlib to `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. On a smaller machine, set `LEAN_NUM_THREADS` to limit build parallelism.

```sh
lake exe cache get
lake build
lake env lean -j1 -s 65536 Check.lean
lake env lean -j1 -s 65536 CheckTradeoff.lean
python3 -B data/double_check.py
```

The [build log](logs/phase3-fresh-build.log) covers a fresh local clone of `5b837f003d4a59408f53b8051cb56a1abf7ef036` with no project build products. The run used a local copy of the nine dependencies and their caches, verified at the revisions in the manifest. The download command above was skipped. The [two-game check](logs/phase3-fresh-check.log) and [tradeoff check](logs/phase3-fresh-tradeoff.log) print 24 axiom reports. Their union is `propext`, `Classical.choice` and `Quot.sound`.

[Check.lean](Check.lean) prints the statements and definitions of the values. It also compares the evaluated main game with [double_table.txt](data/double_table.txt) byte for byte. An independent [Python reconstruction](data/double_check.py) matches all nine weights and 6,735 winning entries out of 31,842 tuples. [CheckTradeoff.lean](CheckTradeoff.lean) prints the seven further tables' dimensions, weight counts, sums of weights, numbers of wins, and a check on ranges and unit weights. These are executable tests. The game proofs have no input files.

Additional checks after building are available with

```sh
python3 -B tools/analysis/check_tree.py --logs logs
lake env lean -j1 -s 65536 --run tools/analysis/Replay.lean
python3 -B tools/analysis/compare_matrixkit.py
```

The first command inspects the imports and the saved reports. The second [replays](logs/phase3-replay.log) the declarations reachable from the 24 theorems through Lean's kernel in a fresh environment that imports only Mathlib. The third [compares](logs/phase3-matrixkit.log) 307 printed signatures and the four module export sets with their pre-replacement versions. That comparison needs the Git history including `a25633d`. See [the verification notes](tools/analysis/README.md) for the scope of the checks.

## Contents

| Path | Contents |
|---|---|
| [paper](paper) | [Markdown](paper/PAPER.md) and generated [LaTeX](paper/paper.tex). The TeX was compiled locally with Tectonic. Author fields remain placeholders. |
| [Connes](Connes) | 1,171 modules including the main game, companion game and all seven Appendix B games. |
| [LeanMipstar](LeanMipstar) | 11 modules with game definitions, the finite-dimensional and commuting models, and supporting lemmas. |
| [third_party/gao-yu-zhi](third_party/gao-yu-zhi/README.md) | 89 ported analysis modules, 11 MatrixKit modules and the single interface module. See the attribution and unresolved licensing issue there. |
| [Support](Support/README.md) | 15 elementary matrix and finite-combinatorics modules that import only Mathlib and one another. |
| [data](data) | The main game table, tests, word list, sum-of-squares certificate and executable checks. |
| [unbuilt](unbuilt/README.md) | Seven historical source excerpts on side results. These lie outside the build. |
| [notes](notes) | Derivation notes and the original draft. Some links refer to the original working layout. |
| [tools](tools) | Reproduction and analysis scripts, including the original companion extraction method. |
| [REVIEW.md](REVIEW.md) | Review history, remaining doubts and a release supplement. |
| [PALOMAR.md](PALOMAR.md), [SUBMISSION.md](SUBMISSION.md) | Historical planning notes. Preparation for the registry uses a separate Lean 4.35 branch. Nothing was submitted. |

## Known gaps

Human review is still needed to check the match between the paper, the model and the formal statements. The exact gap proofs rely on quantitative lemmas supplied in Lean. The prose argument for a qualitative gap quotes Alekseev, Liu and Thom. The formal side results in `unbuilt/` and the prose-only arguments in the paper do not have the same verification as the game proofs.

The upstream formalization has no licence file at the pinned commit. The reduced port and the other code using that work need further review, including a comparison of the port with upstream. The original review also records an unresolved finite-quotient sanity check. See [REVIEW.md](REVIEW.md).

## Licence

See [LICENSE](LICENSE). No licence has been chosen for the project's own contributions. The upstream code remains the work of its authors.
