# Explicit small games separating commuting from finite-dimensional quantum correlations

**Draft. AI-written. Not peer reviewed. No human has checked the mathematics. See the scope of the checks below.**

This repository holds a draft paper and the Lean 4 formalization behind it. The [main theorem](Connes/DoubleGames.lean), [companion theorem](Connes/Clip57.lean) and [seven Appendix B games](Connes/Tradeoff) all build with `lake build`. The [paper](paper/PAPER.md) states the original exponents. This tree also proves [stronger bounds for the same tables](#what-the-proofs-establish).

**Lean 4.35 branch for Palomar.** The [three statements](Challenge.lean)
and [proofs](Solution.lean) passed local comparison and independent kernel
replay on macOS. The same exports also passed in an offline Linux arm64 container.
[PALOMAR.md](PALOMAR.md) gives the evidence, reproduction commands and limits.
The person and licence fields in [formalization.yaml](formalization.yaml)
are placeholders. There has been no registry submission.

## The claim, and how it compares

Two explicit two-player nonlocal games, each with commuting-operator value exactly 1 and a proved upper bound on the value over all finite-dimensional tensor-product strategies:

| | Questions | Answers | Finite-dimensional value | Status of the Lean proof |
|---|---|---|---|---|
| Companion game `C` | 150 × 86 | 3 × 2 | ≤ 1 − 2^−1235 | **Audited by a second AI before dependency reduction. This port was rebuilt from a fresh clone.** |
| Main game `D` | 3 × 3, uniform | 61 × 58 | ≤ 1 − 2^−590 | **Rebuilt from a fresh clone with the upstream analysis dependency. Independent audit remains open.** |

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

* [Double.First.closed](Connes/DoubleGames.lean#L32) proves [Duo.Result](Connes/DuoComplete.lean#L38) for `Double.First.small` with answer sizes 61 and 58 and exponent 590. This includes validity, the dimensions, nine weights, the two value statements, strict separation and minimality of both question counts. [Double.First.uniform](Connes/DoubleGames.lean#L38) proves that each question pair has weight one. [Hinge.Flux.no](Connes/HingeFlux.lean) supplies the matrix obstruction at tolerance 2⁻²⁰⁶. [Binary.necessary](Connes/Binary/Main.lean) proves the lower bounds on question counts.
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

Use elan with the [pinned toolchain](lean-toolchain), Lean v4.35.0-rc3.
From a checkout of this branch, run

```sh
lake exe cache get
lake build
lake build LeanMipstar
lake env lean --tstack=65536 -j1 Check.lean
lake env lean --tstack=65536 -j1 CheckTradeoff.lean
```

The [manifest](lake-manifest.json) pins Mathlib and the original analysis
package by Gao, Yu and Zhi. [Connes/GyzInterface.lean](Connes/GyzInterface.lean)
is the sole import boundary to that package. The Lean 4.28 release uses a
separate backport and a different set of matrix lemmas.

The [build](logs/palomar/build.log) includes the three intentional proof
holes in `Challenge.lean`. The [two-game check](logs/palomar/check.log)
prints the three comparator statements, the relevant definitions and the
underlying axiom reports. It compares the main game to
[data/double_table.txt](data/double_table.txt) byte for byte. The
[additional check](logs/palomar/tradeoff.log) covers Appendix B and the
stronger signed bounds. No proof reads the data file.
The [comparison](logs/palomar/exports.log) covers precisely the three
statements in [comparator.json](comparator.json). Appendix B and the
stronger bounds are outside that comparison.

## Contents

| Path | Contents |
|---|---|
| [paper](paper) | The [Markdown draft](paper/PAPER.md) and [generated TeX](paper/paper.tex). The author details remain placeholders. Build the PDF in `paper/` so its relative source links resolve. |
| [Connes](Connes) | 1,163 proof modules, including the main and companion games and seven additional games. |
| [LeanMipstar](LeanMipstar) | 11 modules defining games, strategies and scores and proving supporting results. |
| [third_party/gao-yu-zhi](third_party/gao-yu-zhi/README.md) | Attribution and a record of the direct upstream dependency. |
| [data](data) | The main game table, tests, word list, sum-of-squares certificate and executable checks. |
| [unbuilt](unbuilt/README.md) | Seven historical source excerpts outside the build. |
| [notes](notes) | Derivation notes and the original draft. Some links refer to the earlier working layout. |
| [tools](tools) | Local comparison, reproduction and analysis scripts. |
| [REVIEW.md](REVIEW.md) | Earlier review and remaining mathematical questions. |
| [PALOMAR.md](PALOMAR.md) and [SUBMISSION.md](SUBMISSION.md) | Registry checks and draft submission planning. |

## Known gaps

Human review is still needed to check the match between the paper, the model and the formal statements. The exact gap proofs rely on quantitative lemmas supplied in Lean. The prose argument for a qualitative gap quotes Alekseev, Liu and Thom. The formal side results in `unbuilt/` and the prose-only arguments in the paper do not have the same verification as the game proofs.

The upstream formalization has no licence file at the pinned commit.
The [attribution notes](third_party/gao-yu-zhi/README.md) identify
additional rights questions about adapted proofs and possible archival
distribution of the dependency.

## Licence

See [LICENSE](LICENSE). No licence has been chosen for the project's own
contributions. The upstream code remains the work of its authors.
