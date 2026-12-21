# Explicit small games separating commuting from finite-dimensional quantum correlations

**Draft. AI-written. Not peer reviewed. No human has checked the mathematics. See the scope of the checks below.**

This repository holds a draft paper and the Lean 4 formalization behind it. The [main theorem](Connes/DoubleGames.lean), [companion theorem](Connes/Clip57.lean) and [seven Appendix B games](Connes/Tradeoff) build with `lake build`, as do the [lower bounds](Connes/LowerBd), `GapFormal.questions31`, `GapFormal.scale_price(_bytes)` and `GapFormal.correlated_power` ([GapFormal](Connes/GapFormal)). The [paper](paper/PAPER.md) states the original exponents in its prose. The lean-mipstar development tree (not this repo) also proves [stronger bounds for the same tables](#what-the-proofs-establish): for the main game, **b = 294** (`Phase3Gap.July.paper`) and, by a further agent, **b = 288** (`AgyGap.AgyDouble.paper`). The prose proof supports only b = 590; the sharper exponents are Lean-only.

## What is new

In the author's assessment (priority claims are the author's; corrections welcome):

1. **Minimal questions (lead result).** A perfect commuting-operator strategy separated from all finite-dimensional strategies with **3 × 3 questions**, which is minimal. The closest explicit predecessor we know is Gao–Yu–Zhi (arXiv:2610.10248), with 1,417,152 × 1,889,684 questions. That two questions per player cannot suffice goes back to Gisin–Méthot–Scarani (2006) for ordinary pseudo-telepathy; here the commuting-operator version is proved in Lean ([Binary.necessary](Connes/Binary/Main.lean)), which shows that each player separately needs at least three questions; so 3 × 3 is minimal on each side.
2. **Small answers: no priority claimed.** Harris (2023, arXiv:2305.18116, p. 21) gives a graph, not explicit, with χ_qc(G) = 3 < χ_qa(G), hence a separation with 3 answers per player. A 3-versus-2-answer separation follows by a simple reduction: Alice answers a colour; Bob receives a vertex and a proposed colour and answers yes or no; near-perfect consistency lets Bob recover a 3-colour measurement. Our contribution here is an explicit, small, quantitatively separated and machine-checked game: companion game `C` (150 × 86 questions, 3 × 2 answers, in this repo). A smaller 97 × 59-question, 3 × 2-answer game (`Jasper.jasper`, b = 370) is proved in the development tree, not yet in this repo.
3. **Small bits.** MIP* = RE (arXiv:2001.04383, §12.3) already gives, without concrete sizes, commuting value 1 against finite-dimensional value ≤ 1/2, and Natarajan–Zhang's constant-question-length hypercompression has unspecified constants. We know of no comparable concrete communication bounds. Ours are below; they come from **separate constructions**, not one game.

| Result | Communication | Status |
|---|---|---|
| Gap 1 − 2^−590 in the prose; Lean down to 2^−288 (main game `D`: 3 × 3 questions, 61 × 58 answers) | log₂(3·3·61·58) ≈ 15.0 bits total | Lean: 2^−590 (`Double.First.closed`) and 2^−302 (`Phase3Gap.Fjord.paper`, in the `Connes` build target but not in the recorded fresh-clone logs) in this repo; 2^−294 and 2^−288 in the development tree only. Dev-tree games of similar total communication reach b = 270 (`July.plainBraid`: 51 × 31 questions, 4 × 4 answers, ≈ 14.6 bits). |
| Finite value ≤ 0.495 | 31 question bits per player; answers fewer than 2^10393 bits | Lean theorem `GapFormal.questions31`, **in this repo** ([Questions.lean](Connes/GapFormal/Questions.lean), checked by [CheckQuestions.lean](CheckQuestions.lean); [build log](logs/port-questions.log) from the porting agent; the development-tree version was independently rebuilt from source 2026-12-19, the ported one not yet). |
| Finite value < 0.499978 | 6,657,612 bits before padding; 832,202 bytes with each message padded to whole bytes | Lean, **in this repo**: `GapFormal.scale_price` and `GapFormal.scale_price_bytes` ([ScalePrice.lean](Connes/GapFormal/ScalePrice.lean); bits and bytes defined in [MessageBits.lean](Connes/GapFormal/MessageBits.lean) as Σ ⌈log₂ n⌉ over the four alphabets, and Σ ⌈⌈log₂ n⌉/8⌉), checked by [CheckGapFormal.lean](CheckGapFormal.lean); [build log](logs/port-gapformal.log) from the porting agent's fresh project build of the original 1,349-module layout; rebuilt in its current 242-module layout as described under [Rebuilding](#rebuilding). The development-tree version was independently rebuilt from source 2026-12-20 (1,281 modules, standard axioms), reusing the upstream game layer as compiled. Not human-reviewed. |
| Finite value ≤ 1/2 (best current bound, ledger read 2026-12-20 17:02 ET) | 3,253,008 bits ≈ 406,626 bytes total | Paper proof with partial Lean checks (arithmetic and conditional transfer steps); not human-reviewed. |

Also in this repo: `GapFormal.correlated_power` ([Correlated.lean](Connes/GapFormal/Correlated.lean)), a conditional repetition theorem. If a comparison game `G` (each player computes a finite label from both questions and their own answer, and the predicate is equality of the labels) has correlation bound 0 ≤ ρ < 1 between its questions, commuting value 1 and finite value ≤ 1 − δ with δ ≥ 0, then for h > 0 the 2h-fold independent power has commuting value 1 and finite value ≤ exp(−2hδ / (3(1 + 2/(1 − ρ)))). Same build log and standard axioms.

## Related work

- Gisin, Méthot, Scarani, *Pseudo-telepathy: input cardinality and Bell-type inequalities* (2006).
- Ji, Natarajan, Vidick, Wright, Yuen, *MIP* = RE* (arXiv:2001.04383).
- Natarajan, Zhang, constant-question-length compression / hypercompression for MIP*.
- Zambrini Cruzeiro, Cabello, *Nature's simplest perfect strategy* (arXiv:2611.36617).
- Harris, *Universality of graph homomorphism games and the quantum coloring problem* (2023, arXiv:2305.18116).
- Gao, Yu, Zhi, arXiv:2610.10248 (explicit binary linear system game separation, formalized in Lean) and arXiv:2612.09484 (synchronous separation with 8 questions and 2 answers).

## Lower bounds

Lean, **in this repo** ([Connes/LowerBd](Connes/LowerBd), statements in [PORT.md](docs/PORT.md), checked by [CheckLowerBd.lean](CheckLowerBd.lean); [build log](logs/port-lower.log), and rebuilt from a fresh clone of the lower-bound commit ebeab5e on 2026-12-20, ([log](logs/lowerbd-fresh-clone.log)); both logs are of the original 28-module layout, and the current 5-module layout was rebuilt as described under [Rebuilding](#rebuilding); the development-tree versions were also independently rebuilt 2026-12-20 (log not in this repo), standard axioms only). Each holds for every game `C` with `C.coValue = 1` and `C.qValue < 1` (any positive gap), with questions `nX, nY` and answers `nA, nB`:

| Theorem | Statement |
|---|---|
| `LowerBd.three_needs_four` | at most 3 questions on a side ⇒ at least 4 answers on that side |
| `LowerBd.binary_needs_six` | at most 2 answers on a side ⇒ at least 6 questions on that side |
| `LowerBd.small_answers_questions` | at most 3 answers on both sides ⇒ at least 4 questions on each side |
| `LowerBd.three_two_six` | answers at most 3 × 2 ⇒ questions at least 4 × 6 |
| `LowerBd.total_size` | nX · nY · nA · nB ≥ 144 (via `LowerBd.local_products`: each side has questions × answers ≥ 12) |
| `LowerBd.total_bits` | log₂ nX + log₂ nY + log₂ nA + log₂ nB ≥ log₂ 144 ≈ 7.17 bits |
| `LowerBd.fixed_bits` | with each message rounded up to whole bits, total ≥ 8 bits |

The qualitative exclusion of three questions with three answers is due to Zambrini Cruzeiro and Cabello ("Nature's simplest perfect strategy", arXiv:2611.36617); no priority is claimed for it. Our proof works with the strategy vectors directly; it adds an explicit loss bound (`LowerBd.ternary_gap`, not among the checked headline statements) and covers unequal alphabet sizes.

The development tree also proves the following. They are **not ported** to this repo and **not independently rebuilt** (only the authoring session's own builds):

* `three_two_five_six`: with commuting value 1, finite value < 1 and answers at most 3 × 2, questions are at least 5 × 6 (strengthens the 4 × 6 row above).
* At gap one half (commuting value 1, finite value ≤ 1/2):
  * `half_large`: on each side, at least 5 questions and 3 answers. At most 5 questions ⇒ at least 9 answers; at most 6 ⇒ at least 7; at most 7 ⇒ at least 6. At most 4 answers ⇒ at least 10 questions; at most 3 answers ⇒ at least 16 questions.
  * `half_1680`: nX · nY · nA · nB ≥ 1680 (supersedes the earlier `half_minimum`, ≥ 1540).
  * `half_twelve`: nA + nB ≥ 12.
  * `half_fixed_bits`: at least 12 bits in total with per-message rounding.
  * `half_free_total`: if the question distribution is a product of the two marginals, nX · nY · nA · nB ≥ 2916.

## The claim, and how it compares

Two explicit two-player nonlocal games, each with commuting-operator value exactly 1 and a proved upper bound on the value over all finite-dimensional tensor-product strategies:

| | Questions | Answers | Finite-dimensional value | Status of the Lean proof |
|---|---|---|---|---|
| Companion game `C` | 150 × 86 | 3 × 2 | ≤ 1 − 2^−1235 | **Audited by a second AI before dependency reduction. The reduced proof was rebuilt from a fresh clone.** |
| Main game `D` | 3 × 3, uniform | 61 × 58 | ≤ 1 − 2^−294 (Lean; the prose proof gives 2^−590; a further Lean theorem gives 2^−288) | **Built with standard axioms only. Not independently audited.** The 590 theorem was rebuilt from a fresh clone. The 294 and 288 theorems are verified in the development tree, **not yet in this repo** (see below). |

Either is an explicit witness that C_qa ≠ C_qc. The comparison below is in the same quantity and the same model throughout (commuting value 1; bound on the supremum over finite-dimensional strategies, equivalently over C_qa).

- **Ji, Natarajan, Vidick, Wright, Yuen** (MIP* = RE, arXiv:2001.04383) proved the separation first, with a constant gap (value ≤ 1/2), by a game that is not explicit in any practical sense.
- **Gao, Yu, Zhi** (arXiv:2610.10248) gave the smallest previous explicit game with a stated gap that we know of: a binary linear system game with 1,417,152 × 1,889,684 questions, 8 × 2 answers and 1 − ω_q ≥ 2^−2^50003, formalized in Lean by them. The audited game `C` has fewer questions (150 × 86), smaller answer sets (3 × 2) and a gap exponent of 1,235 in place of 2^50003. The unaudited game `D` has 3 × 3 questions, which its Lean theorem says is minimal on each side, and gap 2^−294 in Lean (2^−590 in the prose) against Gao–Yu–Zhi's 1,417,152 × 1,889,684 questions, 8 × 2 answers and 2^−2^50003, but larger answer sets (61 × 58).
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
* The [Appendix B proofs](Connes/Tradeoff) use [Skew.no](Connes/SkewSwing.lean) at tolerance 2⁻¹⁹⁶. An intermediate bound at the same game definitions, using [Carry.no](Deprecated/Connes/CarryGames.lean) at 2⁻¹⁹², is superseded by `Phase3Gap.Fjord` and now lives in [Deprecated](Deprecated/README.md), outside the default build: see [Carry.paper](Deprecated/Connes/CarryGames.lean) for the main game and [CarryTrade](Deprecated/Connes/CarryTrade.lean) for the other seven.

Each row gives commuting value one and finite-dimensional value at most **1 − 2⁻ᵇ**. The first exponent is the one in the paper. "Carry" is `Carry.*` in [CarryGames.lean](Deprecated/Connes/CarryGames.lean) / [CarryTrade.lean](Deprecated/Connes/CarryTrade.lean) (built only by `lake build Deprecated`); "July" is `Phase3Gap/July.lean` (Astra); "Agy" is `AgyGap/Wave1.lean`, with `AgyGap/AgyDouble.lean` for the main game (a Gemini-based agent, "agy"). Theorem names have the prefix `MIPStar.Connes.`. Only the paper exponents have prose proofs.

| Questions | Answers | Paper b | Carry b | July b | Agy b | Paper theorem |
|---|---|---:|---:|---:|---:|---|
| 3 × 3 | 61 × 58 | 590 | 562 | 294 | **288** (Wave1: 289) | [Double.First.closed](Connes/DoubleGames.lean) |
| 3 × 3 | 58 × 55 | 620 | 612 | 340 | **334** | [Tradeoff.Shard55.closed](Connes/Tradeoff/Shard55.lean) |
| 10 × 10 | 16 × 16 | 591 | 583 | 307 | **301** | [Tradeoff.Single10.closed](Connes/Tradeoff/Single10.lean) |
| 11 × 11 | 16 × 16 | 541 | 533 | 288 | **282** | [Tradeoff.Single11.closed](Connes/Tradeoff/Single11.lean) |
| 13 × 8 | 16 × 16 | 579 | 571 | 307 | **301** | [Tradeoff.Single13x8.closed](Connes/Tradeoff/Single13x8.lean) |
| 14 × 8 | 16 × 16 | 529 | 521 | 288 | **282** | [Tradeoff.Single14x8.closed](Connes/Tradeoff/Single14x8.lean) |
| 17 × 12 | 16 × 16 | 492 | 484 | 285 | **279** | [Tradeoff.Single17x12.closed](Connes/Tradeoff/Single17x12.lean) |
| 13 × 16 | 16 × 8 | 796 | 788 | 349 | **343** | [Tradeoff.SingleWing.closed](Connes/Tradeoff/SingleWing.lean) |

### Further games (Lean only, no prose, not audited)

`July.lean` and `AgyGap/Wave1.lean` each prove about 100 game statements; the files list them all. A selection from `AgyGap.Wave1` (perfect games: commuting value exactly 1 unless noted):

| Theorem | Questions | Answers | b |
|---|---|---|---:|
| `Wave1.tern` | 3 × 3 | 50 × 46 | 290 |
| `Wave1.kite` / `plover` / `murre` | 3 × 3 | 49 × 49 / 49 × 48 / 50 × 45 | 292 |
| `Wave1.plainFold` (`Fold65` table, 238 unit-weight question pairs) | 65 × 45 | 4 × 4 | 261 |
| `Wave1.dockthirtytwo` | 32 × 32 | 8 × 8 | 316 |
| `Wave1.spinelBalanced` | 92 × 92 | 2 × 2 | 330 — **not a perfect game**: coValue = 4997/5256 and qValue ≤ 4997/5256 − (65/22348512)·2⁻³³⁰ |
| `Wave1.spinelThin` | 126 × 60 | 2 × 2 | 330 — not perfect: coValue = 4037/4200, qValue ≤ 4037/4200 − (13/3425520)·2⁻³³⁰ |

Spinel gives binary-answer separations of the values but not a perfect commuting correlation outside C_qa in the sense of the main game.

**Build status: verified in the development tree, not yet in this repo.** `Phase3Gap.July`, `AgyGap.Wave1`, `AgyGap.AgyDouble` and `AgyGap.CarinaMeridian` are not in this repository. They were built in the lean-mipstar development tree, where `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. A port was attempted but the development tree's versions of about 270 shared modules have diverged from this repo's (this repo refactored them around `GaoYuZhi.Interface`), so it was not completed. None of these theorems has been part of a fresh-clone build or of the replay checks below.

The checks below are mechanical. Independent review of the main game, Appendix B and the stronger bounds remains open.

## UNVERIFIED: amplification to gap 1/2 (paper claims, not formally verified)

**Except where marked, nothing in this section is formally verified or human-reviewed.** The marked exceptions are `questions31` and the 832 kB bound (`scale_price_bytes`), both Lean in this repo; the repetition step behind the latter is `correlated_power`, also Lean in this repo. These are paper arguments written by an AI agent (Codex, "Astra"), audited internally only by AI sub-agents, with parameters found by numerical search. Only small arithmetic identities and conditional implications are checked in Lean. The rest are not theorems of this repository. Write-ups: [notes/amplification](notes/amplification/README.md). Figures as of the development notes of 2026-12-20:

* **Question bits.** A game with independent uniform questions of **31 bits per player**, a deterministic predicate, commuting value 1 and finite-dimensional value **≤ 0.495** (answers fewer than 2^10393 bits). *This one is proved in Lean in this repo* ([Questions.lean](Connes/GapFormal/Questions.lean)): `MIPStar.GapFormal.questions31 : ∃ C : CGame, C.nX = 2^31 ∧ C.nY = 2^31 ∧ (∀ x y, C.toGame.w x y = 1) ∧ C.coValue = 1 ∧ C.qValue ≤ 495/1000`, standard axioms only, the development-tree version rebuilt from source independently of the authoring agent (2026-12-19); the ported version has the porting agent's build log only. A variant with finite value **≤ 0.4999** and answers fewer than 2^993 bits via a capped power is paper-only. Lower bound: at least **3 question bits** per player (log₂ 7 unrounded) for any game with commuting value 1 and finite value ≤ 1/2. Exact minimum open.
* **Total communication** (both questions and both answers, both players; each message padded to whole bytes). Smallest paper bound (ledger read 2026-12-21 UTC): **3,034,592 bits ≈ 379,324 bytes** with variable message lengths under a joint cap, and 3,083,808 bits ≈ 385,476 bytes at fixed widths (development ledger `Dinur/TOTAL.md`, construction `Laurel/PRICE.md`; paper proof with partial Lean checks). A separate construction gives **6,657,612 bits ≈ 832 kB** for finite value < 0.499978 (4,048 trials); it is a Lean theorem in this repo (`GapFormal.scale_price_bytes`; see the table above for its build status). Earlier bounds: 3,253,008, 11,372,808, 13,467,400 (the best in `notes/amplification/communication.pdf`), 14,533,858 and 463,089,040 bits. These bounds are still moving.

Context: cubic bounds for entangled parallel repetition have been announced (OpenAI, "Ten Advances"; ECCC TR26-199; arXiv:2610.21410). They are **unrefereed**, and the constructions above do not rely on them.

## Rebuilding

Install `elan` and use a checkout of the revision under review. The toolchain is Lean v4.28.0. The manifest pins Mathlib to `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. On a smaller machine, set `LEAN_NUM_THREADS` to limit build parallelism.

```sh
lake exe cache get
lake build
lake env lean -j1 -s 65536 Check.lean
lake env lean -j1 -s 65536 CheckTradeoff.lean
lake env lean -j1 -s 65536 CheckFrontier.lean
lake env lean -j1 -s 65536 CheckLowerBd.lean
lake env lean -j1 -s 65536 CheckQuestions.lean
lake env lean -j1 -s 65536 CheckGapFormal.lean
python3 -B data/double_check.py
```

`lake build` builds the `Connes` library: 2,673 modules, and with the 130 modules of the other three libraries that they import, 2,803 in all (before the [size reduction](#size-reduction): 4,457). It does not build what no advertised theorem uses. Those files are in [Deprecated](Deprecated/README.md) (515 moved modules, among them the `Carry` bounds that `Phase3Gap.Fjord` supersedes, and 650 files of unused declarations). They build on request, and `Deprecated/CheckCarry.lean` then prints the `Carry` statements and axioms:

```sh
lake build Deprecated
```

**Measured cost.** From a fresh clone of the merged tree (`f844208`; this revision differs from it in documentation and logs only), after `lake exe cache get`, with `LEAN_NUM_THREADS=8` on a 20-core Apple-silicon machine that was also running other jobs:

| Step | Wall time | Peak memory |
|---|---:|---:|
| `lake build` (10,829 Lake jobs, of which 2,803 are this repository's modules) | 57 min 29 s | 27.5 GB |
| the six check files, `double_check.py` and `check_tree.py` | 11 min 36 s (`CheckFrontier.lean` alone 9 min 13 s) | 1.0 GB |
| `lake build Deprecated`, after the above | 25 min 17 s | 9.1 GB |

Allow 32 GB of memory at eight threads. Fewer threads should need less memory and more time; that was not measured. Before the size reduction the same build took 3 h 23 min with a 27.3 GB peak at the same thread setting, on a busier machine. Logs: [build](logs/golf-fresh-build.log), [checks](logs/golf-fresh-checks.log), [Deprecated](logs/golf-fresh-deprecated.log). The build log has no `sorry` warning and no error. The check files print 196 axiom reports: 195 are `[propext, Classical.choice, Quot.sound]` and one is `[propext, Quot.sound]`. The output of `Check.lean`, `CheckLowerBd.lean`, `CheckQuestions.lean` and `CheckGapFormal.lean` equals the corresponding part of the earlier logs below character for character, and that of `CheckTradeoff.lean` does apart from the `Carry` lines.

The library files no longer print axioms as they build, except [Headlines.lean](Connes/GapFormal/Headlines.lean). The check files above print the axioms of every advertised theorem, and `CheckFrontier.lean` does so for the `Phase3Gap.Fjord` results.

Earlier logs, of earlier layouts of the same statements: the lower bounds, `questions31` and the communication theorems are covered by [port-lower.log](logs/port-lower.log), [lowerbd-fresh-clone.log](logs/lowerbd-fresh-clone.log), [port-questions.log](logs/port-questions.log) and [port-gapformal.log](logs/port-gapformal.log); the port logs were made by the porting agent from fresh project builds (the GapFormal one on base 2643df8 plus the ported package). The [build log](logs/phase3-fresh-build.log) covers a fresh local clone of `5b837f003d4a59408f53b8051cb56a1abf7ef036` with no project build products. The run used a local copy of the nine dependencies and their caches, verified at the revisions in the manifest. The [two-game check](logs/phase3-fresh-check.log) and [tradeoff check](logs/phase3-fresh-tradeoff.log) print 24 axiom reports. Their union is `propext`, `Classical.choice` and `Quot.sound`.

[Check.lean](Check.lean) prints the statements and definitions of the values. It also compares the evaluated main game with [double_table.txt](data/double_table.txt) byte for byte. An independent [Python reconstruction](data/double_check.py) matches all nine weights and 6,735 winning entries out of 31,842 tuples. [CheckTradeoff.lean](CheckTradeoff.lean) prints the seven further tables' dimensions, weight counts, sums of weights, numbers of wins, and a check on ranges and unit weights. These are executable tests. The game proofs have no input files.

Additional checks after building are available with

```sh
python3 -B tools/analysis/check_tree.py --logs logs
lake env lean -j1 -s 65536 --run tools/analysis/Replay.lean
python3 -B tools/analysis/compare_matrixkit.py
```

The first command inspects the imports (among them that nothing outside `Deprecated` imports it and that a root theorem's module reaches every `Connes` module) and the saved reports of the earlier build. The second replays the declarations reachable from its root theorems through Lean's kernel (15 roots now; the [saved log](logs/phase3-replay.log) is of the earlier 24, which included the nine `Carry` results since moved to `Deprecated/`) in a fresh environment that imports only Mathlib. The third [compares](logs/phase3-matrixkit.log) 307 printed signatures and the four module export sets with their pre-replacement versions. That comparison needs the Git history including `a25633d`. See [the verification notes](tools/analysis/README.md) for the scope of the checks.

## Size reduction

Since revision `4685e96` the default build has shrunk from 4,457 modules (463,979 lines, 21.1 MB of Lean) to 2,803 (339,518 lines, 15.1 MB), and its fresh build from 3 h 23 min to 57 min, without a change to any advertised statement:

* unused modules and declarations moved to [Deprecated](Deprecated/README.md), and per-module axiom printouts were dropped (4,036 modules after this step);
* [Connes/LowerBd](Connes/LowerBd) went from 28 modules and 6,952 lines to 5 and 1,904, with a smaller five-question certificate;
* [Connes/GapFormal](Connes/GapFormal) went from 1,349 modules and 101,301 lines to 242 and 68,920.

[docs/GOLF.md](docs/GOLF.md) has the details and what was removed.

## Contents

| Path | Contents |
|---|---|
| [paper](paper) | [Markdown](paper/PAPER.md) and generated [LaTeX](paper/paper.tex). The TeX was compiled locally with Tectonic. Author fields remain placeholders. |
| [Connes](Connes) | 2,673 modules including the main game, companion game, all seven Appendix B games, the lower bounds and the GapFormal port. |
| [Deprecated](Deprecated/README.md) | 515 modules moved out of `Connes` because no advertised theorem uses them (among them the superseded `Carry` bounds), and 650 files with the unused declarations cut from modules that stay. Not part of `lake build`; built by `lake build Deprecated`. |
| [LeanMipstar](LeanMipstar) | 21 modules with game definitions, the finite-dimensional and commuting models, and supporting lemmas. The default build uses 14; the other seven (`NPA`, `ParRep.Anchor`) build with `Deprecated`. |
| [third_party/gao-yu-zhi](third_party/gao-yu-zhi/README.md) | 89 ported analysis modules, 11 MatrixKit modules and the single interface module. See the attribution and unresolved licensing issue there. |
| [Support](Support/README.md) | 15 elementary matrix and finite-combinatorics modules that import only Mathlib and one another. |
| [data](data) | The main game table, tests, word list, sum-of-squares certificate and executable checks. |
| [unbuilt](unbuilt/README.md) | Seven historical source excerpts on side results. These lie outside the build. |
| [notes](notes) | Derivation notes and the original draft. Some links refer to the original working layout. |
| [tools](tools) | Reproduction and analysis scripts, including the original companion extraction method. |
| [REVIEW.md](docs/REVIEW.md) | Review history, remaining doubts and a release supplement. |
| [PALOMAR.md](docs/PALOMAR.md), [SUBMISSION.md](docs/SUBMISSION.md) | Historical planning notes. Preparation for the registry uses a separate Lean 4.35 branch. Nothing was submitted. |

## Known gaps

Human review is still needed to check the match between the paper, the model and the formal statements. The exact gap proofs rely on quantitative lemmas supplied in Lean. The prose argument for a qualitative gap quotes Alekseev, Liu and Thom. The formal side results in `unbuilt/` and the prose-only arguments in the paper do not have the same verification as the game proofs.

The upstream formalization has no licence file at the pinned commit. The reduced port and the other code using that work need further review, including a comparison of the port with upstream. The original review also records an unresolved finite-quotient sanity check. See [REVIEW.md](docs/REVIEW.md).

## Licence

See [LICENSE](LICENSE). No licence has been chosen for the project's own contributions. The upstream code remains the work of its authors.
