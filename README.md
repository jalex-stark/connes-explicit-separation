# Explicit small games separating commuting from finite-dimensional quantum correlations

Small two-player nonlocal games that separate the quantum-commuting correlations C_qc from the quantum-approximate correlations C_qa: the best commuting-operator strategy wins with strictly higher probability than any finite-dimensional strategy can approach. The proofs are in Lean 4 with Mathlib.

| Questions | Answers | Question pairs asked | log₂(pairs·\|A\|·\|B\|) | Commuting value | Gap (at least) | Lean theorem |
|---|---|---:|---:|---|---|---|
| 3 × 3 | 61 × 58 | 9 | 14.96 | 1 | 2^−302 | [`Phase3Gap.Fjord.paper`](https://github.com/jalex-stark/connes-explicit-separation/blob/2916dab9a946fa1e09cd5d89147ba2e8278003aa/Connes/Phase3Gap/Fjord.lean#L35) |
| 97 × 60 | 3 × 2 | 260 | 10.61 | 1 | 2^−342 | [`Phase3Gap.Fjord.nacre`](https://github.com/jalex-stark/connes-explicit-separation/blob/2916dab9a946fa1e09cd5d89147ba2e8278003aa/Connes/Phase3Gap/Fjord.lean#L60) |
| 10 × 10 | 16 × 16 | 100 | 14.64 | 1 | 2^−317 | [`Phase3Gap.Fjord.ten`](https://github.com/jalex-stark/connes-explicit-separation/blob/2916dab9a946fa1e09cd5d89147ba2e8278003aa/Connes/Phase3Gap/Fjord.lean#L41) |
| 108 × 109 | 2 × 2 | 667 | 11.38 | 3059/3222 ≈ 0.949 | 2^−349 | [`Phase3Gap.Fjord.silicaBalanced`](https://github.com/jalex-stark/connes-explicit-separation/blob/2916dab9a946fa1e09cd5d89147ba2e8278003aa/Connes/Phase3Gap/Fjord.lean#L64) |
| 2^1424048 × 2^1424048 | 2^841480 × 2^841480 | at most 2^2848096 | 4,531,056 | 1 | 0.500001 | [`GapFormal.HalfGap.half_gap_bytes`](https://github.com/jalex-stark/connes-explicit-separation/blob/2916dab9a946fa1e09cd5d89147ba2e8278003aa/Connes/HalfGap/Main.lean#L19) |

Each row is a game, and "gap" is a proved lower bound on its commuting value minus its finite-dimensional value. X and Y are Alice's and Bob's question sets, and A and B their answer sets; sizes are listed Alice × Bob. "Question pairs asked" counts the pairs (x, y) that the referee asks with positive probability, and the fourth column is log₂ of the number of ways to choose one asked pair and one answer from each player. The counts 100 and 667 come from evaluating the tables, not from the linked theorems. Any game with commuting value 1 and finite-dimensional value below 1 [has at least log₂ 72 ≈ 6.17](#lower-bounds) in that column. In the rows with commuting value 1, some commuting-operator strategy [wins with probability exactly 1](Connes/Attain/Perfect.lean). Two answers for each player are [impossible](Connes/Binary/Main.lean) with commuting value 1 and finite-dimensional value below 1, but possible once the commuting value is allowed to be smaller.

The first four games are explicit tables; the first has uniformly distributed questions and is [printed here](data/double_table.txt). In the last row the sizes, the number of pairs and the total are upper bounds (about 566 kB in total, [details](#constant-gap)); that game is only proved to exist, and it is far too large to print.

* Three questions per player is [the minimum](Connes/Binary/Main.lean) for any game with commuting value 1 and finite-dimensional value below 1. There are [more games](#explicit-games) and [lower bounds](#lower-bounds) below.
* The idea behind the 3 × 3 game: two nested magic squares lead to a table of tests for a group whose central involution can't survive in approximate matrix models. The [draft paper](paper/PAPER.md) explains it, with the weaker gap 2^−590.
* Also here: a [short proof](paper/i3322/i3322.pdf) and [formalization](Connes/I3322/Main.lean) of a [known result](#what-is-new-and-prior-work), that the Bell inequality I₃₃₂₂ reaches its maximal quantum value only in infinite dimension.
* **Caveat:** Lean checks all the theorems listed below, but the proofs and most of the writing are by AI and have not been reviewed by a person. In particular, no person has carefully checked that the Lean statements say what the prose says. See [what to trust](#what-to-trust), [provenance](#provenance) and [how to verify](#how-to-verify). Corrections, and pointers to anything similar, are welcome.

**Notation.** For a game G, `coValue` is the supremum of the winning probability over commuting-operator strategies (ω_qc) and `qValue` is the supremum over finite-dimensional tensor-product strategies (ω_q, which is also the maximum over C_qa). "Questions m × n" means m questions for Alice and n for Bob, and likewise for answers. The definitions are in [LeanMipstar/Game/Defs.lean](LeanMipstar/Game/Defs.lean) (216 lines).

## Results proved here

Full theorem names are `MIPStar.Connes.<name>` for the games and `MIPStar.<name>` for names beginning `GapFormal.`, `LowerBd.` or `I3322.`. Words such as `Fjord`, `Clip57`, `Double.First` and `Shard55` in these names are arbitrary codenames from the development and carry no meaning; [docs/GLOSSARY.md](docs/GLOSSARY.md) lists them. In particular `Phase3Gap.Fjord.paper` is the sharper Lean-only bound for the paper's game, not the bound the paper proves in prose.

### Explicit games

| Theorem | File | Statement |
|---|---|---|
| `Phase3Gap.Fjord.paper` | [Connes/Phase3Gap/Fjord.lean](Connes/Phase3Gap/Fjord.lean) | Game **D**: 3 × 3 questions, 61 × 58 answers, `coValue = 1`, `qValue ≤ 1 − 2^−302`; and any game with `coValue = 1` and `qValue < 1` has at least 3 questions on each side. |
| `Double.First.closed`, `Double.First.uniform` | [Connes/DoubleGames.lean](Connes/DoubleGames.lean) | The same game D with `qValue ≤ 1 − 2^−590`, the bound whose proof the paper explains in prose; all nine question pairs have weight 1 (uniform distribution). |
| `Binary.necessary` | [Connes/Binary/Main.lean](Connes/Binary/Main.lean) | Every game with `coValue = 1` and `qValue < 1` has at least 3 questions on each side, at least 2 answers on each side, and at least 3 answers on one side. Hence 3 × 3 questions is minimal on each side. |
| `Clip57.separation`, `Clip57.sizes` | [Connes/Clip57.lean](Connes/Clip57.lean) | Game **C**: 150 × 86 questions, 3 × 2 answers, `coValue = 1`, `qValue ≤ 1 − 2^−1235`. |
| `Phase3Gap.Fjord.nacre` | [Connes/Phase3Gap/Fjord.lean](Connes/Phase3Gap/Fjord.lean) | A game with fewer questions and a larger gap than C: 97 × 60 questions, 3 × 2 answers, 260 weight entries, all equal to 1, `coValue = 1`, `qValue ≤ 1 − 2^−342`. |
| `Phase3Gap.Fjord.silicaBalanced` | [Connes/Phase3Gap/Fjord.lean](Connes/Phase3Gap/Fjord.lean) | A game with two answers per player, whose commuting value is **not** 1: 108 × 109 questions, 2 × 2 answers, `coValue = 3059/3222`, `qValue ≤ coValue − 2^−349`. The question distribution is not uniform: in the evaluated table 11,105 of the 11,772 weights are 0. |

All four games are given as concrete tables; D is also printed in [data/double_table.txt](data/double_table.txt), and the last two in [Nacre.txt](data/frontier/Nacre.txt) and [SilicaBalanced.txt](data/frontier/SilicaBalanced.txt).

Seven further explicit games trade questions against answers. Each theorem states the sizes, the number of weight entries (one per question pair), `coValue = 1` and `qValue ≤ 1 − 2^−b`. That every question pair has weight 1 is not part of these statements; it follows from the general lemmas `Tradeoff.Single.Plan.cgame_weight`, `Tradeoff.SingleRect.Plan.cgame_weight` and `Shard.weight`, and is confirmed by evaluation in `CheckTradeoff.lean`. The first exponent is the one cited in the paper's Appendix B (`….closed` in [Connes/Tradeoff](Connes/Tradeoff)); the second is the sharper bound for the same table in [Fjord.lean](Connes/Phase3Gap/Fjord.lean).

| Game | Questions | Answers | b (`Tradeoff.….closed`) | b (`Phase3Gap.Fjord.…`) |
|---|---|---|---:|---:|
| `Shard55` | 3 × 3 | 58 × 55 | 620 | 346 (`trade`) |
| `Single10` | 10 × 10 | 16 × 16 | 591 | 317 (`ten`) |
| `Single11` | 11 × 11 | 16 × 16 | 541 | 294 (`eleven`) |
| `Single13x8` | 13 × 8 | 16 × 16 | 579 | 317 (`thirteen`) |
| `Single14x8` | 14 × 8 | 16 × 16 | 529 | 294 (`fourteen`) |
| `Single17x12` | 17 × 12 | 16 × 16 | 492 | 290 (`seventeen`) |
| `SingleWing` | 13 × 16 | 16 × 8 | 796 | 355 (`wing`) |

### Lower bounds

Each theorem in [Connes/LowerBd/Bits.lean](Connes/LowerBd/Bits.lean) and [Connes/LowerBd/Support.lean](Connes/LowerBd/Support.lean) holds for every game with `coValue = 1` and `qValue < 1`, with any question distribution; nX, nY are the numbers of questions and nA, nB the numbers of answers, and `asked` is the number of question pairs of positive weight.

| Theorem | Statement |
|---|---|
| `LowerBd.three_needs_four` | at most 3 questions on a side ⇒ at least 4 answers on that side |
| `LowerBd.binary_needs_six` | at most 2 answers on a side ⇒ at least 6 questions on that side |
| `LowerBd.small_answers_questions` | at most 3 answers on both sides ⇒ at least 4 questions on each side |
| `LowerBd.three_two_six` | answers at most 3 × 2 ⇒ questions at least 4 × 6 |
| `LowerBd.total_size` | nX · nY · nA · nB ≥ 144 |
| `LowerBd.total_bits` | log₂ nX + log₂ nY + log₂ nA + log₂ nB ≥ log₂ 144 ≈ 7.17 |
| `LowerBd.fixed_bits` | ⌈log₂ nX⌉ + ⌈log₂ nY⌉ + ⌈log₂ nA⌉ + ⌈log₂ nB⌉ ≥ 8 |
| `LowerBd.support_size` | asked · nA · nB ≥ 72 |
| `LowerBd.support_bits` | log₂ asked + log₂ nA + log₂ nB ≥ log₂ 72 ≈ 6.17 |

For comparison, game D has 3 · 3 · 61 · 58 = 31,842, about 15.0 bits.

### Constant gap

The smallest total communication proved here is 566,382 bytes, by `GapFormal.HalfGap.half_gap_bytes`. It is an existence theorem: the proof constructs the game, but the construction has not been given a name of its own, and like the two named games below it uses classical choice and is far too large to print.

The 31-bit game and the 832 kB game are specific games defined in Lean, `GapFormal.questions31Game` and `GapFormal.scalePriceGame`, and the theorems below about these two games are proved for them: each of those existence statements is derived from the named game's specification theorem (`questions31Game_spec`, `scalePriceGame_spec`). Both definitions are `noncomputable`, because a few components (for example encodings, enumerations and families of masks or lists) are selected by classical choice from finite, explicitly described sets; [docs/GAMES.md](docs/GAMES.md) describes both referees and lists these choices and how each could be replaced by a finite search or fixed data. No executable referee is provided, and neither game could be written down: `questions31Game` has 2^31 questions per side and answers of between 2^10392 and 2^10393 bits, and `scalePriceGame` has at most 2^2,060,303 questions and answers of at most 1,268,503 bits per side. This distinguishes them from games D and C, which are literal tables.

| Theorem | File | Statement |
|---|---|---|
| `GapFormal.questions31` | [Connes/GapFormal/Questions.lean](Connes/GapFormal/Questions.lean) | There exists a game with 2^31 questions for each player (31 bits each), every question pair of weight 1 (independent uniform questions), `coValue = 1` and `qValue ≤ 0.495`. The witness is `questions31Game`. |
| `GapFormal.questions31_answers` | [Connes/GapFormal/NamedQuestions.lean](Connes/GapFormal/NamedQuestions.lean) | The same game (`questions31Game`) with the same conjuncts, and in addition answers of at most 2^10393 − 1 bits per player: `C.nA ≤ 2^(2^10393-1)` and `C.nB ≤ 2^(2^10393-1)`. Each answer set has exactly 2^L members, where L is the answer length in bits, and `questions31AnswerBits_range` proves 2^10392 < L < 2^10393. So the answer length is singly exponential and the alphabet doubly exponential, in contrast with the 832 kB game, whose answers are at most 1,268,503 bits. |
| `GapFormal.HalfGap.half_gap_bytes` | [Connes/HalfGap/Main.lean](Connes/HalfGap/Main.lean) | There exists a game with `coValue = 1`, `qValue < 0.499999`, at most 2^1424048 questions and 2^841480 answers per player, so that the four messages of one play total at most 4,531,056 bits, or 566,382 bytes. The game is a 2,843-fold parallel repetition, conditioned on both players' question lists and required replies fitting fixed length budgets. The theorem bounds message lengths only and says nothing about the question distribution. |
| `GapFormal.scale_price`, `GapFormal.scale_price_bytes` | [Connes/GapFormal/ScalePrice.lean](Connes/GapFormal/ScalePrice.lean) | There exists a game with `coValue = 1`, `qValue < 0.499978`, at most 2^2060303 questions and 2^1268503 answers per player, so that the four messages of one play (two questions, two answers, each sent as a fixed-length string) total at most 6,657,612 bits, or 832,202 bytes when each message is rounded up to whole bytes. The witness is `scalePriceGame`. The theorem bounds message lengths only and says nothing about the question distribution (which [docs/GAMES.md](docs/GAMES.md) describes in prose). |
| `GapFormal.correlated_power` | [Connes/GapFormal/Correlated.lean](Connes/GapFormal/Correlated.lean) | A parallel-repetition bound. Let G be a game whose predicate has the form "Alice's label equals Bob's label", each label computed from both questions and that player's answer, and whose two questions have maximal correlation at most ρ, where 0 ≤ ρ < 1. If `coValue = 1` and `qValue ≤ 1 − δ` with δ ≥ 0, then for h > 0 the 2h-fold parallel repetition has `coValue = 1` and `qValue ≤ exp(−2hδ / (3(1 + 2/(1 − ρ))))`. |

### The Bell inequality I₃₃₂₂

`I3322.main` ([Connes/I3322/Main.lean](Connes/I3322/Main.lean)) concerns the Bell inequality I₃₃₂₂, with three questions and two answers per player. It is separate from the games above: here the finite-dimensional and commuting values are equal. Its maximal quantum value β satisfies:

* 1/4 < β ≤ 0.31;
* β is the supremum over finite-dimensional tensor-product strategies, and none of them reaches it;
* β is the maximum over commuting-operator strategies, and a strategy on ℓ²(ℤ) ⊗ ℓ²(ℤ) attains it.

`I3322.not_isClosed_q` deduces that the set of finite-dimensional correlations with three questions and two answers per player is not closed.

**This is not a new result.** It was proved in several independent works from August and September 2026, of which Connor's carries the earliest date (see [prior work](#what-is-new-and-prior-work)). A three-page [proof](paper/i3322/i3322.pdf) ([source](paper/i3322/i3322.tex)), which is mostly Connor's argument with two steps replaced by more elementary ones, accompanies the formalization.

### What "explicit" and "value 1" mean here

A game is called *explicit* in this repository only when the theorem is about a named, computable Lean term (a finite list of weights and of winning answer tuples) that can be evaluated and printed. Games D and C, `nacre`, `silicaBalanced` and the seven further games are explicit in this sense. `questions31Game` and `scalePriceGame` are specific named games, but not explicit in this sense: they are `noncomputable` definitions in which a few components are selected by classical choice from finite, explicitly described sets (see [docs/GAMES.md](docs/GAMES.md)), no executable referee is provided, and the games are far too large to print. The 566,382-byte result is weaker still in this respect: it states only that such a game exists.

Except for `silicaBalanced`, the theorems in the tables state "commuting value 1", a supremum. The supremum is attained: `Connes.Attain.perfect_realization` ([Connes/Attain/Perfect.lean](Connes/Attain/Perfect.lean)) proves that every finite game with `coValue = 1` has a commuting-operator strategy that wins with probability exactly 1, and [Connes/Attain/Headlines.lean](Connes/Attain/Headlines.lean) states this for D, C, `questions31Game`, `scalePriceGame` and the 566,382-byte game. The proof uses compactness of the set of commuting correlations and does not describe the strategy.

`silicaBalanced` is the only game listed above with commuting value below 1. A few more games of that kind are in [Deprecated](Deprecated/README.md).

## What is new, and prior work

Priority statements are the author's assessment; corrections are welcome. The paper's related-work section has more detail.

* **Three questions per player.** We know of no earlier game, explicit or not, with 3 × 3 questions, commuting value 1 and finite-dimensional value below 1. The closest explicit predecessor we know is the binary linear system game of Gao–Yu–Zhi (arXiv:2610.10248): 1,417,152 × 1,889,684 questions, 8 × 2 answers, 1 − ω_q ≥ 2^−2^50003, formalized in Lean by its authors. That two questions cannot suffice is, for tensor-product strategies and exactly perfect play, Gisin–Méthot–Scarani, IJQI 5:525 (2007), Thm 1 (no 2 × n pseudo-telepathy); `Binary.necessary` is the corresponding statement for commuting value 1.
* **Small answers: no priority claimed.** The first synchronous game with 3 answers, a perfect qc strategy and no perfect qa strategy that we are aware of is due to Harris [arXiv:2109.04859, Remark 4.9; QIC 22 (2022)]; Harris [arXiv:2305.18116, pp. 20–21] turns it into a non-explicit graph H with χ_qc(H) = 3 < χ_qa(H). A 3 × 2-answer game with ω_qc = 1 and ω_qa < 1 (strict, no quantified gap) follows from this by a short reduction, sketched in the paper; the sketch is not machine-checked and not independently reviewed. Two answers on both sides cannot give a perfect separation (Cleve–Høyer–Toner–Watrous for finite dimensions; attributed to Yu–Zhi for commuting operators by Gao–Yu–Zhi, arXiv:2612.09484). What game C adds is an explicit table of moderate size with a quantified gap and a machine-checked proof. We make no priority claim for `nacre` or `silicaBalanced` either.
* **Lower bounds.** Zambrini Cruzeiro–Cabello [arXiv:2611.36617, Thm 1] prove that every quantum correlation in the scenario they denote (3,m,3,n), for arbitrary finite m and n, admits a deterministic assignment on its support, so that a game in that scenario with a perfect quantum strategy has a perfect classical one; this excludes three questions with three answers. They extend it to commuting operators (App. D) and to one measurement with unboundedly many outcomes (App. C). `LowerBd.three_needs_four` is a Lean formalization of essentially their result; the proof here adds an explicit loss bound (`LowerBd.ternary_gap`). No priority is claimed for it, and we have not made a systematic literature search for the other rows.
* **Constant gap.** Ji–Natarajan–Vidick–Wright–Yuen, MIP\* = RE, arXiv:2001.04383 v4, §12.3, Thm 12.10, give a game with commuting value 1 and finite-dimensional value ≤ 1/2 (non-explicit sizes; no explicit value-1 strategy). Natarajan–Zhang, Quantum free games, arXiv:2302.04322, Thm 54, compress question length to a universal constant Q₀, not specified; that this yields a constant-question-length separation is our inference, not stated there. We know of no earlier concrete bounds of the kind in `questions31`, `scale_price` and `half_gap_bytes`.
* **I₃₃₂₂: no priority claimed.** Pál and Vértesi (arXiv:1006.3032) found the strategies and conjectured that no finite dimension suffices. Connor (*Maximal I₃₃₂₂ Violation Requires Infinite Local Dimension*, preprint dated 1 August 2026) and Coladangelo (arXiv:2609.06038) each prove both attainment in infinite dimension and non-attainment in finite dimension. Pauwels (arXiv:2608.29734) proves non-attainment, with the core formalized in Lean. Douglas (arXiv:2609.05555; first announced in early August 2026), Krohn-Grimberghe (arXiv:2609.29693) and Mghirbi (Zenodo 22688831) also each prove both halves. The proof formalized here is mostly Connor's, with a path expansion after Pauwels and a localisation estimate from Coladangelo. We have not searched for other formalizations of the full statement.
* **What earlier work has and this does not.** A constant gap for an explicit game together with the complexity-theoretic theorem (Ji et al.); the exact classical value and the rigid binary-linear-system form (Gao–Yu–Zhi); the synchronous two-answer case (Gao–Yu–Zhi, arXiv:2612.09484, also formalized in Lean). The gaps of our explicit games are tiny. The group behind the games is a variant of those of Alekseev–Liu–Thom (arXiv:2609.37761), Gao–Yu–Zhi and Wang–Zhi (arXiv:2610.01536), and part of the Lean development is a port of Gao–Yu–Zhi's code ([third_party/gao-yu-zhi](third_party/gao-yu-zhi/README.md)).

## How to verify

Install `elan`; the toolchain (Lean v4.28.0) and Mathlib revision are pinned. Then

```sh
lake exe cache get
lake build
lake env lean -j1 -s 65536 Check.lean   # likewise the other eight Check*.lean files
```

The check files print the advertised statements and the axioms each depends on, which are `propext`, `Classical.choice` and `Quot.sound` only (what each file covers is listed in [docs/BUILD.md](docs/BUILD.md)). A full build takes about an hour and a quarter at eight threads; allow 32 GB of memory. Each group of results can be built separately, in between 1 and 64 minutes: [docs/BUILD.md](docs/BUILD.md) has the per-result targets, measured costs, the remaining check commands and the recorded logs.

The default build has 2,549 modules (2,413 in `Connes`, 101 in the third-party port, 15 in `Support`, 20 in `LeanMipstar`). A further 1,569 files of superseded or unused material are in [Deprecated](Deprecated/README.md) and build only on request.

## What to trust

[docs/TRUST.md](docs/TRUST.md) lists the roughly 450 lines of Lean that a reader must check to know what the theorems say, explains each statement, and records caveats (choices made by `Classical.choice` inside the constant-gap games, heavy use of `decide +kernel`, raised resource limits) and open audit points.

## Provenance

The Lean proofs and most of the prose in this repository were produced by AI systems under the author's direction. Every theorem listed above is machine-checked by the Lean kernel. The prose, including the paper and the notes, has not been peer reviewed, and no person has yet checked line by line that the formal statements match the prose. Stronger statements from a separate development tree and from unreviewed notes are not results of this repository; they are listed, marked as unverified, in [docs/UNPORTED.md](docs/UNPORTED.md).

## Contents

| Path | Contents |
|---|---|
| [paper](paper) | The draft paper: [Markdown source](paper/PAPER.md) and generated [LaTeX](paper/paper.tex). Also the note on [I₃₃₂₂](paper/i3322/i3322.pdf). |
| [Connes](Connes) | The proofs. |
| [LeanMipstar](LeanMipstar) | Definitions of games, strategies and values, and supporting lemmas. |
| [third_party/gao-yu-zhi](third_party/gao-yu-zhi/README.md) | 89 Lean modules ported from the formalization that accompanies Gao–Yu–Zhi, arXiv:2610.10248 (the repository named in that paper, at the commit the paper cites), and an 11-module matrix library derived from it. They are included so that the proofs here can be rebuilt and compared with their source. The authors have released their code under the MIT License. Details are in the README there. |
| [Support](Support/README.md) | Elementary matrix and combinatorics lemmas that import only Mathlib. |
| [Deprecated](Deprecated/README.md) | Superseded bounds and unused declarations, outside the default build. |
| [data](data), [logs](logs), [tools](tools) | The table of game D and executable checks; build and check logs; analysis scripts. |
| [docs](docs) | [BUILD.md](docs/BUILD.md) (building and checking), [TRUST.md](docs/TRUST.md) (what the statements say), [GLOSSARY.md](docs/GLOSSARY.md) (codenames used in file and theorem names), [UNPORTED.md](docs/UNPORTED.md) (claims not proved here), [GOLF.md](docs/GOLF.md) and [PORT.md](docs/PORT.md) (history of the size reduction and of the ported results). |
| [notes](notes), [unbuilt](unbuilt/README.md) | Working notes, a historical review note, and unreviewed write-ups; historical source excerpts outside the build. These are not maintained, and some links in them refer to an earlier layout. |

## Licence

The project's own Lean sources, tools, data and logs are under the [Apache License 2.0](LICENSE); the paper and documentation are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code ported or adapted from Gao, Yu and Zhi's formalization is their work and is under the [MIT License](third_party/gao-yu-zhi/LICENSE); see [NOTICE](NOTICE) and the [third-party README](third_party/gao-yu-zhi/README.md).
