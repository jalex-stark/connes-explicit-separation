# Trust guide: what the headline Lean theorems say

This guide is for a reader who wants to know what has to be read, and believed, in order to
trust the results listed in the [README](../README.md). It was written by an AI reader from the
Lean sources (reading only: definitions were followed through imports) and has not been
reviewed by a person. It does not replace human review. Line numbers refer to the files as
they are in this revision.

Contents: [what to read](#a-what-to-read) · [caveats](#b-caveats) ·
[statement by statement](#c-statement-by-statement) · [open audit points](#d-open-audit-points-ranked)

---

## (a) What to read

Lean's kernel checks the proofs. What a reader must check is that the *statements* mean what
the README and the paper say. For that it is enough to read the following. (Words such as
`Fjord`, `Clip57` and `Double.First` in the names are arbitrary codenames; see
[GLOSSARY.md](GLOSSARY.md).)

| What | File:lines | Lines |
|---|---|---|
| Trusted base: games, strategies, values, `CGame` | `LeanMipstar/Game/Defs.lean` 1–216 | 216 |
| `CGame.IsValid` (used inside `Duo.Result`) | `LeanMipstar/Game/Valid.lean` 62 | 1 |
| `Duo.Result` (shape of the 3×3 theorems) | `Connes/DuoComplete.lean` 34–37 | 4 |
| Main game D statements | `Connes/DoubleGames.lean` 13, 29–36 | ~10 |
| Sharper bound for D, the seven further tables and the two small-answer games | `Connes/Phase3Gap/Fjord.lean` 35–65 | ~25 |
| Result types of the two small-answer games | `Connes/Phase3Wing/Harp.lean` 31–42; `Connes/Phase3Gap/FlintBinary.lean` 10–19 | ~20 |
| Result types of the seven further tables (`tiny b = (1/2)^b`) | `Connes/Tradeoff/Single.lean` 453–462; `Connes/Tradeoff/SingleRect.lean` 495–504; `Connes/CrownTuned.lean` 12 | ~20 |
| `Binary.necessary` | `Connes/Binary/Main.lean` 87–88 | 2 |
| Companion game C | `Connes/Clip57.lean` 782–801 | ~20 |
| Seven lower bounds | `Connes/LowerBd/Bits.lean` 469, 486, 1440, 1449, 1467, 1478, 1484, 1494 | ~25 |
| Two lower bounds counting asked question pairs, with the definitions `pairs` and `asked` | `Connes/LowerBd/Support.lean` 116, 366–367, 371–372, 407–408 | ~8 |
| `messageBits`, `messageBytes` | `Connes/GapFormal/MessageBits.lean` 12–19 | 8 |
| `questions31` | `Connes/GapFormal/Questions.lean` 52–54 | 3 |
| `questions31_answers` | `Connes/GapFormal/NamedQuestions.lean` 233–236 | 4 |
| `scale_price(_bytes)` | `Connes/GapFormal/ScalePrice.lean` 35–46 | ~12 |
| `HalfGap.half_gap_bytes` | `Connes/HalfGap/Main.lean` 19–23 | 5 |
| Attainment of value 1 | `Connes/Attain/Perfect.lean` 18–20; `Connes/Attain/Headlines.lean` | ~40 |
| `I3322.main`, `not_isClosed_q`, `bell`, `L2`, `SpatialStrategy` | `Connes/I3322/Main.lean` 231–235, 252; `Dilate.lean` 162–165; `Reflect.lean` 17; `Strategy.lean` 25–49 | ~40 |
| `Tsirelson.q`, `Tsirelson.qc`, `Spatial.tensorOp` | `LeanMipstar/NPA/Correlations.lean` 92–106; `LeanMipstar/Spatial/Tensor.lean` 78–82 | ~20 |
| `correlated_power` + `Comparison`, `Correlation`, `avg` | `Connes/GapFormal/Correlated.lean` 11–16; `Connes/GapFormal/Games.lean` 14–28 | ~20 |
| `Game.pow` | `LeanMipstar/ParRep/Pow.lean` 35–38 | 4 |

Total: roughly 450 lines of Lean. Everything else (about 2,400 `.lean` files and 350,000 lines in
`Connes/`, `LeanMipstar/`, `third_party/` and `Support/`) is proof and needs only to be
accepted by the kernel. The check files print `[propext, Classical.choice, Quot.sound]` as the
axioms of every advertised theorem. In those four folders there is no `sorry`, no `axiom`
declaration, no `native_decide`, no `ofReduceBool` and no `implemented_by` (text search).

What this reading found:

1. The trusted base is a faithful, standard formalisation: complex finite-dimensional
   tensor-product strategies with POVMs and pure states (qValue = the C_q / C_qa value, a sup),
   and commuting-operator strategies with POVMs on any complex Hilbert space in `Type` (coValue,
   a sup). No junk-value loophole affects the headline statements (§1.9).
2. The 3×3 game D and the companion game C are concrete, computable terms (`def`, `#eval`-able,
   and D is compared byte-for-byte with `data/double_table.txt` by `Check.lean`). These two
   games, the seven further tables and the two small-answer games are *exhibited*.
3. `questions31`, `questions31_answers` and `scale_price(_bytes)` are proved about specific
   named games, `questions31Game` and `scalePriceGame`. These definitions are noncomputable
   (inside `noncomputable section`): a few components (enumerations, encodings, mask and list
   families, field representations) are selected by `Classical.choice` from finite, explicitly
   described sets; see [GAMES.md](GAMES.md). No executable referee is provided and the games
   are far too large to print, so they are named but not *exhibited* in the sense of point 2.
   `half_gap_bytes` states existence only; its witness is not a named definition.
4. `questions31_answers` bounds the answers of the same game: at most 2^10393 − 1 bits per
   side; `questions31AnswerBits_range` gives the exact length L with 2^10392 < L < 2^10393.
5. `coValue = 1` is a statement about a supremum. That the supremum is *attained* is a separate
   theorem, `Attain.perfect_realization`: every game with finite question and answer sets and
   `coValue = 1` has a commuting-operator strategy with winning probability exactly 1.
   `Connes/Attain/Headlines.lean` states it for D, C, `questions31Game`, `scalePriceGame` and the
   566,382-byte game, and `CheckAttain.lean` prints the statements. The proof is by compactness. For D, C and the seven further tables the proofs
   also build a strategy directly, in lemmas such as `Double.full` in `Connes/DoublePerfect.lean`
   and `Tradeoff.Single.perfect_strat`.

---

## (b) Caveats

* **Choice inside the named constant-gap games.** `questions31Game` and `scalePriceGame` are
  noncomputable definitions; some of their components are selected by `Classical.choice`
  (chosen injections and enumerations, field representations, `Nonempty` eliminations; see §3
  below and [GAMES.md](GAMES.md)). The witness of `half_gap_bytes` is built with the
  same kinds of choice. No game table is produced. Games D and C and the seven further tables are
  explicit terms, and so are the two small-answer games `nacre` and `silicaBalanced`.
* **Suprema.** `coValue = 1` and `qValue ≤ …` are statements about suprema; attainment of the
  commuting value is a separate theorem (point 5 above).
* **`decide +kernel`.** 2,092 lines in 99 files of `Connes/` close finite checks by
  `decide +kernel`, that is, by evaluation inside the kernel. This trusts nothing beyond the
  kernel, but the kernel's evaluator carries more of the weight than in a typical Mathlib
  development, and the terms are large.
* **Limits.** `maxHeartbeats` is raised in many files, up to 39,000,000, and set to `0`
  (no limit) in 16 files; `maxRecDepth` is raised up to 80,000; Lean runs with
  `--tstack=65536` (see `lakefile.toml`). These settings affect whether and how fast a proof
  elaborates. They do not affect soundness.
* **Executable checks are not theorems.** The byte-for-byte comparison of game D with
  `data/double_table.txt`, the count of 424 unit weights and 1,546 winning tuples for game C,
  and the sizes printed by the check files are `#eval` output, run as compiled code. The
  theorems refer to the Lean terms, not to the data files.
* **Message length is not referee cost.** `messageBits` counts the four fixed-length messages
  of one play. For `scale_price` and `half_gap_bytes` the question distribution is not stated, so nothing is
  claimed about the randomness the referee needs.
* **Third-party code.** `third_party/gao-yu-zhi` (101 modules) and `Support` were searched for
  `sorry`, `axiom` and `native_decide` only. They contain proofs, not definitions used in the
  advertised statements.
* **No human review.** See the provenance paragraph of the README.

---

## (c) Statement by statement

### 1. The trusted base `LeanMipstar/Game/Defs.lean` (216 lines)

#### 1.1 `Game` (lines 37–45)

```lean
structure Game (X Y A B : Type*) where
  w : X → Y → ℝ
  w_nonneg : ∀ x y, 0 ≤ w x y
  V : X → Y → A → B → Bool
```
A two-prover one-round game: a nonnegative **unnormalised** real weight on question pairs and a
Boolean predicate. Standard, except that the distribution is `w / total` (line 59:
`μ x y := G.w x y / G.total`). If `total = 0`, Lean's `x / 0 = 0` makes every `μ` zero and all
values 0 (proved in `Valid.lean`). Arbitrary (correlated) question distributions are allowed;
there is no requirement of product distribution unless a theorem says so.

#### 1.2 `winProb` (63–64)

`winProb G p = Σ_x Σ_y μ(x,y) Σ_{a,b} [V x y a b] p(x,y,a,b)`. Standard. `Corr` (line 47) is any
real function; `Corr.IsProb` lives in `Basic.lean`, not the trusted base, but every strategy
correlation is proved to satisfy it and the value definitions only range over strategy
correlations, so this is harmless.

#### 1.3 `cValue` (66–72)

`sSup {winProb (detCorr f g)}` over deterministic `f : X → A`, `g : Y → B`. Standard (shared
randomness does not help). A finite set, so the sup is a max when the set is nonempty; if `X`
nonempty and `A` empty the set is empty and `sSup ∅ = 0` (Lean junk). Not used in any headline.

#### 1.4 `POVM` (77–81)

Matrices `E a : Matrix ι ι ℂ`, each `PosSemidef`, summing to `1`. **Complex**, POVM (not PVM;
`IsProjective` is defined but not imposed). Standard; POVMs vs PVMs gives the same value via
Naimark in finite dimensions (with dimension increase, which is irrelevant to a sup over all
dimensions).

#### 1.5 `QStrategy` and `QStrategy.corr` (89–102)

A unit vector `ψ : ιA × ιB → ℂ` (`star ψ ⬝ᵥ ψ = 1`), a POVM on `ℂ^ιA` per Alice question, on
`ℂ^ιB` per Bob question; `corr x y a b = Re ⟨ψ, (A^x_a ⊗ B^y_b) ψ⟩` (Kronecker product indexed by
`ιA × ιB`, matching `ψ`'s index). Pure states only, which loses nothing (purification in a larger
finite dimension). `.re` drops an imaginary part that is zero for PSD operators.

#### 1.6 `qValue` (118–122)

```lean
noncomputable def qValue (G : Game X Y A B) : ℝ :=
  sSup {v | ∃ (ιA ιB : Type) (_ : Fintype ιA) (_ : DecidableEq ιA) (_ : Fintype ιB)
    (_ : DecidableEq ιB) (S : QStrategy X Y A B ιA ιB), G.winProb S.corr = v}
```
Sup over **all finite dimensions** (index types in `Type`, arbitrary finite cardinality, possibly
different on the two sides). This is ω_q(G), the sup over C_q, equal to the max over C_qa. It is
not a max; nothing in the theorems claims that it is attained. `qValue ≤ 1` is proved
(`Basic.lean:251`), and boundedness is proved inside `le_qValue` (`Basic.lean:211`), so `sSup`
is the genuine supremum whenever the set is nonempty. Empty index types are allowed but the unit
vector forces them nonempty. The `DecidableEq` instance is existential data and cannot affect
the value.

`qWinSet` / `entReq` (113, 126): least local dimension achieving `p`; not used by any headline
reviewed here.

#### 1.7 `CoStrategy` and `coValue` (134–160)

```lean
structure CoStrategy (X Y A B : Type*) [Fintype A] [Fintype B]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  ψ : H;  norm_ψ : ‖ψ‖ = 1
  alice : X → A → H →L[ℂ] H;  bob : Y → B → H →L[ℂ] H
  alice_pos : ∀ x a, (alice x a).IsPositive;  bob_pos : ...
  alice_sum : ∀ x, ∑ a, alice x a = 1;  bob_sum : ...
  comm : ∀ x y a b, alice x a * bob y b = bob y b * alice x a
...
def Game.coValue G := sSup {v | ∃ (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (S : CoStrategy X Y A B H), G.winProb S.corr = v}
```
Complex Hilbert space (complete inner-product space), bounded positive operators summing to the
identity, every Alice element commuting with every Bob element, `corr = Re ⟨ψ, A^x_a B^y_b ψ⟩`.
Standard ω_qc with POVMs (equivalent to PVMs by a commuting Naimark dilation, standard; not
proved here).

Subtleties a referee might raise:
- **Universe**: `H : Type` (universe 0). Not a restriction in substance: every correlation is
  realised on the separable cyclic subspace (stated in the docstring, *not proved*). Since `Type`
  contains all separable Hilbert spaces (e.g. `ℓ²`), the set is the standard one.
- **Separability not required**: harmless (more spaces, same correlations).
- **Sup, not max**: the Lean statement `coValue = 1` only says sup = 1. The sup is attained, by
  `Game.coValue_attained` (`LeanMipstar/NPA/Correlations.lean`).
- Boundedness: `coValue_le_one` (`Basic.lean:274`); `le_coValue` (256) needs bddAbove and it is
  proved. So `coValue = 1` cannot be a junk value (junk would be 0).
- `qValue_le_coValue` is proved (`Basic.lean:371`), so the model is consistent with
  C_qa ⊆ C_qc.

#### 1.8 `CGame`, `weight`, `toGame` (167–192)

```lean
structure CGame where
  nX nY nA nB : ℕ
  weights : List (ℕ × ℕ × ℕ)
  wins : List (ℕ × ℕ × ℕ × ℕ)
def weight (C) (x y) := ((C.weights.filter fun e => e.1 = x ∧ e.2.1 = y).map fun e => e.2.2).sum
def toGame (C) : Game (Fin C.nX) (Fin C.nY) (Fin C.nA) (Fin C.nB) where
  w x y := C.weight x y
  V x y a b := decide ((x.1, y.1, a.1, b.1) ∈ C.wins)
```
A finite description: natural-number weights (duplicates add; entries out of range are
silently ignored), and a list of winning tuples (out-of-range tuples ignored). `CGame.qValue`,
`coValue` etc. (194–203) are the values of `toGame`. A `Primcodable` instance (212) is for
computability statements, irrelevant here.

Consequences: `weights.length` is the number of **list entries**, not the number of
positive-weight pairs (entries may be duplicates, zero, or out of range). For game D the
conjunct `weights.length = 9` is supplemented by the theorem `Double.First.uniform` (every pair
has weight 1), and together they force exactly one entry of weight 1 per pair. For the seven
further tables the theorems state only the number of entries (`nX · nY`); unit weight on every
pair follows from general lemmas (`Tradeoff.Single.Plan.cgame_weight`,
`Tradeoff.SingleRect.Plan.cgame_weight`, `Shard.weight`) that no check file prints, and from the
evaluation in `CheckTradeoff.lean`. `Clip57.sizes` says only `weights.length ≤ 424`.

#### 1.9 Junk values and degenerate games

- `nX = 0` or `nY = 0` or zero total weight ⇒ `μ ≡ 0` ⇒ all values 0. `nA = 0` or `nB = 0` ⇒
  no POVMs exist on nonzero spaces ⇒ strategy sets empty ⇒ values `sSup ∅ = 0`
  (`Valid.lean`: `qValue_eq_zero_of_isDegenerate`, `coValue_eq_zero_of_isDegenerate`).
- Every headline either assumes or proves `coValue = 1` (or a positive value), which excludes all
  degenerate cases. Hence no headline is trivialised by `nX = 0` etc.
- Upper bounds on `qValue` cannot be satisfied by junk, because the set is proved bounded
  (if it were unbounded, `sSup` would be 0 and `qValue ≤ 1 − ε` would be vacuous; it is not).

### 2. Headline statements

`Duo.Result` (`Connes/DuoComplete.lean:34–37`), used for every 3×3 theorem:
```lean
def Result (A : CGame) (x y p : ℕ) : Prop :=
  A.IsValid ∧ A.nX = 3 ∧ A.nY = 3 ∧ A.nA = x ∧ A.nB = y ∧
  A.weights.length = 9 ∧ A.coValue = 1 ∧ A.qValue ≤ 1 - (1/2:ℝ)^p ∧ A.qValue < 1 ∧
  ∀ D : CGame, D.coValue = 1 → D.qValue < 1 → A.nX ≤ D.nX ∧ A.nY ≤ D.nY
```
with `IsValid C := 0 < C.toGame.total ∧ 0 < C.nA ∧ 0 < C.nB` (`Valid.lean`). So "gap exponent b"
means exactly **qValue ≤ 1 − 2^−b** (with coValue = 1). The last conjunct is the minimality
clause (a restatement of `Binary.necessary`'s question bounds).

#### 2.1 `Binary.necessary` (`Connes/Binary/Main.lean:87–88`)
```lean
theorem necessary (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    3 ≤ C.nX ∧ 3 ≤ C.nY ∧ 2 ≤ C.nA ∧ 2 ≤ C.nB ∧ (3 ≤ C.nA ∨ 3 ≤ C.nB)
```
Any game (any question distribution, any weights) with commuting value 1 and finite-dimensional value < 1 has
≥ 3 questions per side, ≥ 2 answers per side, and ≥ 3 answers on at least one side. Hypothesis is
the *sup* coValue = 1, which makes the theorem stronger than a statement about perfect strategies.
Does not say anything about games with coValue < 1 but coValue > qValue (non-perfect separations).

#### 2.2 Main game D
`Connes/DoubleGames.lean:13, 29, 35`:
```lean
def small := game w p Weft.Equal.board 61 58
theorem closed : Duo.Result small 61 58 590
theorem uniform (x y : J) : small.toGame.w x y = 1
```
Reading: D has 3×3 questions, 61×58 answers, uniform weights on all 9 pairs (so the uniform
product distribution on 3×3), coValue = 1, qValue ≤ 1 − 2^−590, and 3×3 is minimal among all
CGames with coValue = 1 > qValue.

`Connes/Phase3Gap/Fjord.lean:35`:
```lean
theorem paper : Duo.Result Double.First.small 61 58 302
```
Same game, exponent 302; this is the strongest bound for D in this repository. Its statement
and axioms are printed by `CheckFrontier.lean`. The same file proves the seven further tables
at exponents 346, 317, 294, 317, 294, 290 and 355 (`trade`, `ten`, `eleven`, `thirteen`,
`fourteen`, `seventeen`, `wing`).

Does NOT say: that value 1 is attained by a commuting-operator strategy (this is
`Attain.small_attained`); anything about the
classical value; anything about how close qValue is to 1 from below (only an upper bound);
the "standard axioms only" fact (that is a `#print axioms` output, in `Check.lean`, not a theorem).

#### 2.3 Game C (`Connes/Clip57.lean:782–801`)
```lean
theorem sizes : game.nX = 150 ∧ game.nY = 86 ∧ game.nA = 3 ∧ game.nB = 2 ∧ game.weights.length ≤ 424
theorem separation : game.coValue = 1 ∧ game.qValue ≤ 1 - (1/2:ℝ)^1235 ∧ game.qValue < 1
```
The weights are **not** stated to be uniform, and the distribution is the normalised `weights`
list (424 entries summing to 424 by `#eval`, which is executed, not proved). No
`IsValid` conjunct, but coValue = 1 implies validity.

#### 2.3b The two small-answer games (`Connes/Phase3Gap/Fjord.lean:60, 64`)
```lean
theorem nacre : Phase3Wing.Harp.Result Phase3Wing.Nacre.game 97 60 260 943 342
theorem silicaBalanced : FlintBinary.Result Phase3Wing.Silica.balanced 108 109 349
```
`nacre`: a valid game with 97×60 questions, 3×2 answers, 260 weight entries, all equal to 1, 943
winning tuples, coValue = 1 and qValue ≤ 1 − 2^−342. That the 260 entries are at distinct question
pairs is not part of the statement.

`silicaBalanced`: a valid game with 108×109 questions and 2×2 answers, **coValue = 3059/3222**
(about 0.949, not 1) and qValue ≤ coValue − 2^−349. The statement gives the number of weight entries
(108·109 = 11,772) but not the weights, which are not uniform: in the evaluated table 11,105 of them
are 0. By `Binary.necessary`, a game with coValue = 1 and qValue < 1 cannot have two answers on both
sides, so a commuting value below 1 is unavoidable here.

#### 2.4 The nine `LowerBd` theorems (`Connes/LowerBd/Bits.lean` and `Support.lean`)
All take `(C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1)`:
- 469 `three_needs_four`: `(C.nX ≤ 3 → 4 ≤ C.nA) ∧ (C.nY ≤ 3 → 4 ≤ C.nB)`
- 1440 `binary_needs_six`: `(C.nA ≤ 2 → 6 ≤ C.nX) ∧ (C.nB ≤ 2 → 6 ≤ C.nY)`
- 486 `small_answers_questions` (+ `nA ≤ 3`, `nB ≤ 3`): `4 ≤ C.nX ∧ 4 ≤ C.nY`
- 1449 `three_two_six` (+ `nA ≤ 3`, `nB ≤ 2`): `4 ≤ C.nX ∧ 6 ≤ C.nY`
- 1478 `total_size`: `144 ≤ C.nX * C.nY * C.nA * C.nB` (via 1467 `local_products`: `12 ≤ nX*nA ∧ 12 ≤ nY*nB`)
- 1484 `total_bits`: `logb 2 144 ≤ logb 2 nX + logb 2 nY + logb 2 nA + logb 2 nB`
- 1494 `fixed_bits`: `8 ≤ clog 2 nX + clog 2 nY + clog 2 nA + clog 2 nB`
- `Support.lean` 371 `support_size`: `72 ≤ asked C * C.nA * C.nB`, where `asked C` (366) is the number of
  question pairs with `0 < C.weight x y`
- `Support.lean` 407 `support_bits`: `logb 2 72 ≤ logb 2 (asked C) + logb 2 nA + logb 2 nB`

All are universal over CGames, arbitrary (correlated) distributions; hypotheses are satisfiable
(D satisfies them), so not vacuous. They are about *perfect* separations (coValue = 1) only;
they say nothing about separations with coValue < 1 (for example `silicaBalanced`, §2.3b, whose
commuting value is below 1).

#### 2.5 `GapFormal.questions31` (`Connes/GapFormal/Questions.lean:52–54`)
```lean
theorem questions31 :
    ∃ C : CGame, C.nX = 2^31 ∧ C.nY = 2^31 ∧
      (∀ x y, C.toGame.w x y = 1) ∧ C.coValue = 1 ∧ C.qValue ≤ 495/1000
```
"Weight 1 on every pair" with nX = nY = 2^31 encodes: each player gets a uniformly random 31-bit
string, **independently** (product uniform distribution). coValue = 1 and qValue ≤ 0.495.
The witness is `questions31Game`. This theorem states no bound on nA, nB; `questions31_answers`
(`NamedQuestions.lean:233–236`) does, for the same witness:
```lean
theorem questions31_answers :
    ∃ C : CGame, C.nX = 2^31 ∧ C.nY = 2^31 ∧ (∀ x y, C.toGame.w x y = 1) ∧
      C.coValue = 1 ∧ C.qValue ≤ 495/1000 ∧
      C.nA ≤ 2^(2^10393-1) ∧ C.nB ≤ 2^(2^10393-1)
```
Answers have at most 2^10393 − 1 bits; the exact length L satisfies 2^10392 < L < 2^10393
(`questions31AnswerBits_range`). Answer length singly exponential, alphabet doubly exponential.

#### 2.6 `scale_price`, `scale_price_bytes` (`Connes/GapFormal/ScalePrice.lean:35–46`)
```lean
theorem scale_price_bytes :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202
theorem scale_price : (same without the messageBytes conjunct)
```
The game `scalePriceGame` has commuting value 1, finite-dimensional value < 0.499978, and alphabet sizes bounded so
that the four messages fit in 6,657,612 bits (832,202 bytes when each message is rounded to whole
bytes). The question distribution is **not** stated (no uniformity, no product structure);
it is that of `scalePriceGame` (described in prose in [GAMES.md](GAMES.md)). `messageBits` is the sum of four `Nat.clog 2`
(see §4.2), i.e. fixed-length codes per alphabet; it is implied by the four size bounds
(`MessageBits.lean:scale_caps`), so the `messageBits` conjunct adds nothing beyond arithmetic.

#### 2.6a `HalfGap.half_gap_bytes` (`Connes/HalfGap/Main.lean:19–23`)
```lean
theorem half_gap_bytes :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499999/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^1424048 ∧ C.nY ≤ 2^1424048 ∧ C.nA ≤ 2^841480 ∧ C.nB ≤ 2^841480 ∧
      messageBits C ≤ 4531056 ∧ messageBytes C ≤ 566382
```
The same form as `scale_price_bytes` with smaller sizes (566,382 bytes in place of 832,202) and a
value bound closer to 1/2. It is a bare existence statement: no named game is defined for its
witness. As for `scale_price`, the question distribution is not stated. `CheckHalfGap.lean`
restates the theorem with `messageBits` and `messageBytes` written out.

#### 2.7 `GapFormal.correlated_power` (`Connes/GapFormal/Correlated.lean:11–16`)
```lean
theorem correlated_power (G : Game X Y A B) {ρ δ : ℝ} {h : ℕ}
    (cmp : Comparison G) (mc : Correlation G ρ)
    (hr : 0 ≤ ρ) (hr' : ρ < 1) (hd : 0 ≤ δ)
    (hq : G.qValue ≤ 1 - δ) (hc : G.coValue = 1) (hh : 0 < h) :
    (G.pow (2*h)).coValue = 1 ∧
    (G.pow (2*h)).qValue ≤ Real.exp (-(2*(h:ℝ)*δ/(3*(1+2/(1-ρ)))))
```
Here `X Y A B : Type` with `Fintype`, and `A`, `B` nonempty (variables declared at `Correlated.lean:6–7`). A parallel-repetition bound for
"comparison" games whose question pair has maximal correlation ≤ ρ < 1. Only even powers. Hypotheses
are satisfiable (e.g. product distributions give ρ = 0 by `Correlation`'s definition).

#### 2.8 `I3322.main`, `I3322.not_isClosed_q` (`Connes/I3322/Main.lean`)

The Bell functional is `I3322.bell` (`Connes/I3322/Dilate.lean`), applied to a correlation with
questions in `Fin 3` and answers in `Bool`. With `true` as the counted outcome and questions
numbered from 1 it is

  −A₂ − B₁ − 2B₂ + A₁B₁ + A₁B₂ + A₂B₁ + A₂B₂ − A₁B₃ + A₂B₃ − A₃B₁ + A₃B₂.

A one-player probability is read off as a sum over the other player's answer at that player's
first question. For the correlations of strategies the choice of question does not matter.
`CheckI3322.lean` restates the functional with every term written out.

The sets of correlations are `Tsirelson.q` (finite-dimensional tensor-product strategies, as in
1.5) and `Tsirelson.qc` (commuting-operator strategies, as in 1.7), both in
`LeanMipstar/NPA/Correlations.lean`. The attaining strategy is a `SpatialStrategy`
(`Connes/I3322/Strategy.lean`): a unit vector in the completed tensor product of two Hilbert
spaces, with POVMs acting on the two factors through `Spatial.tensorOp`
(`LeanMipstar/Spatial/Tensor.lean`). Here both spaces are ℓ²(ℤ). That spatial strategies are
commuting-operator strategies is proved (`SpatialStrategy.toCo`), so β bounds them as well.

The number `I3322.β` is defined as a supremum over sequences of labels and weights, but the
theorem identifies it with the three quantum values, so its definition need not be read. The bound
`β ≤ 31/100` is not sharp; the numerical value is about 0.250875 (Pál and Vértesi).

### 3. Explicitness

**Game D.** `Double.First.small := game w p Weft.Equal.board 61 58`, where `w`, `p`
(`Connes/DoubleFirst.lean:33, 51`) are built from literal lists (`rows`, `cols`, `left`, `right`,
`main`, …) and `Weft.Equal.board := plan.board Braid.Frame.table` (`Connes/Weft/Equal.lean:40`).
All are `def`s; `Check.lean` `#eval`s the term and compares it byte-for-byte with
`data/double_table.txt`. The proof of `wins` does use `obtain ⟨G,_,⟨v⟩⟩ := Braid.solution`, but
that is inside a proof and does not affect the term. **Explicit: yes, a concrete computable
term.** (The data-file comparison is an `#eval`, i.e. compiled code, not a kernel theorem; the
Lean term itself is the authoritative definition.)

**Game C.** `Clip57.game := Clip.game scheme` (`Clip57.lean:60`), concrete lists (`probes`
etc.); `Check.lean` `#eval`s sizes and counts. Explicit in the same sense.

*The chains below describe the proofs as of the existence-only version; the witnesses are now
packaged as the named definitions `questions31Game` (`NamedQuestions.lean:223`) and
`scalePriceGame` (`NamedScalePrice.lean:158`), which fix the same kinds of choices with
`Classical.choice`. See [GAMES.md](GAMES.md) for the current list.*

**`questions31`.** Witness chain: `Stage.terminal` (`Advance.lean:115`) eliminates the
existential `Stage m v` (`AffinePower.lean:15`: `∃ A B … V, Comparison (freeGame V) ∧ …`) and
`Nonempty` families/layouts (`obtain ⟨W⟩ := schedule_families…`, `obtain ⟨L⟩ := layouts.2.2`,
where `layouts` is proved by `layout_exists`), then `finish` (`AffinePower.lean:25`) applies
`uniform_description` (`Tables.lean:55`), which is itself an `∃` built from
`Fintype.equivFin` (noncomputable, uses `Quot.out`/choice) under `open scoped Classical`. The
answer types `A B` are existentially quantified types whose cardinality is never reported (in that version; `questions31Game_spec` now gives nA = nB = 2^questions31AnswerBits).
**Named, not exhibited.** The game is the definition `questions31Game`; its table depends on
choices made by `Classical.choice`, and no executable referee is provided.

**`scale_price`.** Witness chain: `scale_price_trial` uses
`obtain ⟨F,K,…⟩ := Feed.exists_front` (`CircuitArray.lean:64`), which picks
`GaloisField 2 18` (a splitting field: classical, noncomputable), a field `T` from
`Second.available` (an existence lemma), and `Classical.choice h`, plus
`Module.finBasis` and `Design.available`. Further down: `Codec.pack` (`Codec.lean:200`) is an
**arbitrary injection chosen by `Classical.choice`** of answer tuples into fixed-width strings;
`Capped.weights` (`Capped.lean:188`) chooses an integer realisation of weights by
`Classical.choice`; `EncodingSource.lean:514–524` chooses "books" by `Classical.choice`; then
`describe … Fintype.equivFin`. **Named, not exhibited.** The game is `scalePriceGame`; its predicate depends on
choices made by `Classical.choice` (which do not affect the values, by the invariance lemmas, but do mean there
is no specific table).

**`half_gap_bytes`.** The proof repeats a trial similar to that of `scale_price`, over
`GaloisField 2 18` and `GaloisField 2 7`, with components chosen by `Classical.choice`. The game is
the 2,843-fold repetition conditioned on both question tuples being admissible, that is, on their
lengths and the lengths of the required replies fitting fixed budgets (`restrict` in
`Connes/HalfGap/Game/Condition.lean`). There is no overflow symbol. **Neither named nor exhibited.**

**What "explicit" means in this repository.** A game is called explicit only when the Lean
theorem is about a named, closed, computable term of type `CGame` (finite lists of weights and
winning tuples) that can be evaluated and printed. That holds for D, C and the seven further
tables. It does not hold for `questions31Game` and `scalePriceGame`, which are specific named but
noncomputable games, far too large to print, or for the unnamed witness of `half_gap_bytes`.

### 4. Definitions outside the trusted base that the headlines use

#### 4.1 `Game.pow` (`LeanMipstar/ParRep/Pow.lean:35–38`)
```lean
def pow (G : Game X Y A B) (n : ℕ) : Game (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) where
  w x y := ∏ i, G.w (x i) (y i)
  V x y a b := decide (∀ i, G.V (x i) (y i) (a i) (b i) = true)
```
Standard parallel repetition: i.i.d. question pairs (`μ_pow` proves `μⁿ`), win iff all
coordinates win. As named.

#### 4.2 `messageBits`, `messageBytes` (`Connes/GapFormal/MessageBits.lean:12–19`)
`messageBits C = ⌈log₂ nX⌉ + ⌈log₂ nY⌉ + ⌈log₂ nA⌉ + ⌈log₂ nB⌉` (`Nat.clog 2`, with
`clog 2 0 = clog 2 1 = 0`); `messageBytes` rounds each to whole bytes. A fixed-length-code count of
one play's four messages. It ignores the randomness the referee needs to sample questions from a
non-uniform distribution; for `scale_price` and `half_gap_bytes` the distribution is not stated, so "communication"
here is just message length, not referee cost. As named, with that caveat.

#### 4.3 `Comparison` (`Games.lean:14–16`)
```lean
def Comparison G := ∃ (C : Type) (_ : Fintype C) (f : X → Y → A → C) (g : X → Y → B → C),
    ∀ x y a b, G.V x y a b = true ↔ f x y a = g x y b
```
The predicate is "Alice's label equals Bob's label", where each label may depend on **both**
questions and the player's own answer. A genuine restriction (e.g. `a = 0 ∨ b = 0` is not of
this form). As named.

#### 4.4 `Correlation` (`Games.lean:24–28`)
For all real `f : X → ℝ`, `g : Y → ℝ` with mean zero under the marginals of `μ`,
`|E[f g]| ≤ ρ √E[f²] √E[g²]`. This is "maximal correlation ≤ ρ" (Hirschfeld–Gebelein–Rényi).
As named. Note it is a hypothesis about the question law only.

#### 4.5 Result structures
`Duo.Result` (§2) is what the main 3×3 theorems use. The `Phase3Wing` structures (e.g.
`Nest.Result`, `NestResult.lean:32`: fields `valid, nX, nY, nA, nB, weights, co, finite,
strict`) have the same shape with `finite : g.qValue ≤ 1 - tiny p`, where
`Crown.tiny n := (1/2 : ℝ)^n` (`Connes/CrownTuned.lean:12`). The result types of the seven
further tables, `Tradeoff.Single.Result` and `Tradeoff.SingleRect.Result`, are structures with
fields `valid, nX, nY, nA, nB, weights, co, q, strict` and `q : G.qValue ≤ 1 - tiny b`.
Caution: `Phase3Gap.FlintBinary.Result` (`co : g.coValue = 3059/3222`), and some result types in
`Deprecated/`, describe games whose commuting value is below 1. Those are separations of the two
values, not games of commuting value 1, and a summary that lists them with the games above should
state their commuting value.

### 5. Suspicious or noteworthy

- **No vacuity found.** Every headline either constructs a game with coValue = 1 (non-degenerate)
  or assumes coValue = 1 (satisfied by D). `Comparison`/`Correlation` are satisfiable.
- **`coValue = 1` vs a perfect strategy.** These statements give the supremum; `Connes/Attain`
  gives a strategy with winning probability 1 (see (a), point 5).
- **`decide +kernel` and limits**: see (b).
- **`Classical.choice` in game construction**: yes for `questions31`, `scale_price`
  and `half_gap_bytes` (see §3); no
  for D and C terms.
- `third_party/` and `Support/` were grepped only for `sorry`/`axiom`/`native_decide` (none found);
  not otherwise read.

---

## (d) Open audit points (ranked)

1. **Answer sizes of the 31-bit game** are now bounded by `questions31_answers` (resolved).
2. **Choice inside `questions31Game` / `scalePriceGame`.** Components pass through
   `Classical.choice` (`CircuitArray.lean:70`, `Codec.lean:200`, `Capped.lean:189`,
   `EncodingSource.lean:514–524`, `Fintype.equivFin`). The unnamed witness of `half_gap_bytes` makes
   the same kinds of choice.
3. **Attainment** is now stated in `Connes/Attain`, in general and for D, C, `questions31Game`,
   `scalePriceGame` and the 566,382-byte game (resolved).
4. **`scale_price` and `half_gap_bytes` distributions unstated.** Unlike `questions31`, no uniformity; the message
   count excludes the referee's sampling cost.
5. **Commuting-operator model choices** (POVM not PVM, `H : Type`, no separability): standard and
   harmless, but the separable-reduction remark in `Defs.lean` is unproved; a referee may want it
   cited.
6. **Game C distribution.** `sizes` gives at most 424 weight entries; that there are exactly
   424, each of weight one, is `#eval` output only.
7. **Match between the prose proof and the Lean proof.** The paper's argument gives exponent
   590 and is not what the kernel checked line by line; the exponent 302 has no prose proof.
8. **Not determined by reading**: the content of `third_party/gao-yu-zhi` beyond a text
   search, and whether the port matches its upstream.
