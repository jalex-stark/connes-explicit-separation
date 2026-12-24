# Additional Lean results

All files below belong to the existing Lake libraries. The default `Connes` target
builds their proofs. The check files at the repository root print the statements
and axiom sets. The only axioms are `propext`, `Classical.choice`
and `Quot.sound`. The game and value definitions are the release's
[LeanMipstar.Game.Defs](../LeanMipstar/Game/Defs.lean).

## Lower bounds

[CheckLowerBd.lean](../CheckLowerBd.lean) checks the seven statements against explicit
types. The [build and check log](../logs/port-lower.log) starts with no project
artifacts. The five-question certificate is included as Lean data in
[FiveData](../Connes/LowerBd/FiveData.lean), which imports nothing. The kernel checks
its integer identities during the build
([FiveCert0](../Connes/LowerBd/FiveCert0.lean), [FiveCert1](../Connes/LowerBd/FiveCert1.lean),
[FiveCert](../Connes/LowerBd/FiveCert.lean)). All proofs are in
[Bits.lean](../Connes/LowerBd/Bits.lean). The log is of the earlier 28-module layout
of the same statements.

```sh
lake build Connes.LowerBd.Bits
lake env lean -j1 -s 65536 CheckLowerBd.lean
```

The following signatures are in `namespace MIPStar.LowerBd`.
The hypothesis `C.qValue < 1` allows an arbitrarily small positive gap.

[Bits.lean](../Connes/LowerBd/Bits.lean) gives the following bounds for small question and answer alphabets.

```lean
theorem three_needs_four (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    (C.nX ≤ 3 → 4 ≤ C.nA) ∧ (C.nY ≤ 3 → 4 ≤ C.nB)

theorem small_answers_questions (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1)
    (ha : C.nA ≤ 3) (hb : C.nB ≤ 3) : 4 ≤ C.nX ∧ 4 ≤ C.nY
```

The same file treats binary answers on either side.

```lean
theorem binary_needs_six (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    (C.nA ≤ 2 → 6 ≤ C.nX) ∧ (C.nB ≤ 2 → 6 ≤ C.nY)

theorem three_two_six (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1)
    (ha : C.nA ≤ 3) (hb : C.nB ≤ 2) : 4 ≤ C.nX ∧ 6 ≤ C.nY
```

[Bits.lean](../Connes/LowerBd/Bits.lean) distinguishes the product of alphabet sizes,
the sum of real logarithms, and the sum of four separately rounded binary widths.

```lean
theorem total_size (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    144 ≤ C.nX * C.nY * C.nA * C.nB

theorem total_bits (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    Real.logb 2 144 ≤ Real.logb 2 C.nX + Real.logb 2 C.nY +
      Real.logb 2 C.nA + Real.logb 2 C.nB

theorem fixed_bits (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    8 ≤ Nat.clog 2 C.nX + Nat.clog 2 C.nY + Nat.clog 2 C.nA + Nat.clog 2 C.nB
```

## Named games and the answer length

Both [referees](GAMES.md) have fixed, noncomputable names. The proofs build the
named games from the trial data before proving the bounds. Both original existential
theorems now use these names as their witnesses. The two names, both game specifications and
`questions31_answers` use exactly `propext`, `Classical.choice` and `Quot.sound`.
The arithmetic lemma `questions31AnswerBits_range` uses only `propext`.
The [build and check log](../logs/port-named-games.log) covers both modules and
[CheckQuestions.lean](../CheckQuestions.lean) and [CheckGapFormal.lean](../CheckGapFormal.lean).

[NamedQuestions.lean](../Connes/GapFormal/NamedQuestions.lean) defines
`MIPStar.GapFormal.questions31Game : CGame` by enumerating the actual terminal
inspection. Counting all pairs of affine maps at each stage gives the same exact
power of two for each answer alphabet. The exponent is the length of either
fixed-width answer, strictly between `2^10392` and `2^10393` bits.

```lean
namespace MIPStar.GapFormal

theorem questions31AnswerBits_range :
    2^10392 < questions31AnswerBits ∧ questions31AnswerBits < 2^10393

theorem questions31Game_spec :
    let C := questions31Game
    C.nX = 2^31 ∧ C.nY = 2^31 ∧ (∀ x y, C.toGame.w x y = 1) ∧ C.coValue = 1 ∧
      C.qValue ≤ 495/1000 ∧ C.nA = 2^questions31AnswerBits ∧ C.nB = 2^questions31AnswerBits

theorem questions31_answers :
    ∃ C : CGame, C.nX = 2^31 ∧ C.nY = 2^31 ∧ (∀ x y, C.toGame.w x y = 1) ∧
      C.coValue = 1 ∧ C.qValue ≤ 495/1000 ∧
      C.nA ≤ 2^(2^10393-1) ∧ C.nB ≤ 2^(2^10393-1)

end MIPStar.GapFormal
```

[NamedScalePrice.lean](../Connes/GapFormal/NamedScalePrice.lean) defines
`MIPStar.GapFormal.scalePriceGame : CGame` using the two finite fields, the cubic
source and the physical protocol. The trial and the capped product are the same
ones used by `scale_price_trial`, `scale_price_trials` and `scale_price_bytes`.

```lean
namespace MIPStar.GapFormal

theorem scalePriceGame_spec :
    let C := scalePriceGame
    C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202

end MIPStar.GapFormal
```

## Independent uniform questions

[Questions.lean](../Connes/GapFormal/Questions.lean) closes the two intermediate
stages at 66 and 59 bits and constructs the final table. Both question alphabets
have size `2^31`. Every question pair has weight one, so normalizing the
weights gives the independent uniform law. The game uses the Boolean predicate
of `CGame.toGame`.

```lean
namespace MIPStar.GapFormal

theorem questions31 :
    ∃ C : CGame, C.nX = 2^31 ∧ C.nY = 2^31 ∧
      (∀ x y, C.toGame.w x y = 1) ∧ C.coValue = 1 ∧ C.qValue ≤ 495/1000

end MIPStar.GapFormal
```

[CheckQuestions.lean](../CheckQuestions.lean) checks the type and axioms.
See the [build and check log](../logs/port-questions.log).

```sh
lake build Connes.GapFormal.Questions
lake env lean -j1 -s 65536 CheckQuestions.lean
```

The proof uses the public tensor construction
([Amplify.Product](../Connes/Amplify/Product.lean)) and game definitions.
[ParRep.Pow](../LeanMipstar/ParRep/Pow.lean) defines independent repetition. The
proofs no longer use attainment of the commuting value: they take a maximum over
the closure of the finite probability tables instead. The product-correlation
identities ([Amplify.Power](../Deprecated/Connes/Amplify/Power.lean)) are therefore outside the
default build; `lake build Deprecated` builds them. The
[compactness proof](../LeanMipstar/NPA/Correlations.lean) of attainment is used by
[Connes/Attain](../Connes/Attain/Perfect.lean).

## Total communication and repetition

[CheckGapFormal.lean](../CheckGapFormal.lean) prints the theorem types, definitions
and axioms. [Headlines.lean](../Connes/GapFormal/Headlines.lean) checks the main
signatures in a single environment. `Connes.GapFormal` has 244 modules at the named-games port,
18 of them used for `questions31`. The
[build and check log](../logs/port-gapformal.log) is of the earlier layout of the
same statements (1,349 modules, 66 for `questions31`) and their local dependencies.
See [BUILD.md](BUILD.md) for the logs of the current tree.

```sh
lake build Connes.GapFormal.Headlines
lake env lean -j1 -s 65536 CheckGapFormal.lean
```

### Scale Price

[ScalePrice.lean](../Connes/GapFormal/ScalePrice.lean) constructs a single finite
game with commuting value 1 and finite-dimensional value strictly below 0.499978.
The signatures in this section are in `namespace MIPStar.GapFormal`.

```lean
theorem scale_price :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧
      C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧ messageBits C ≤ 6657612

theorem scale_price_bytes :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202
```

[MessageBits.lean](../Connes/GapFormal/MessageBits.lean) charges each of the four
transmissions its own least fixed binary width, `Nat.clog 2 n` for an alphabet
of size `n`. For the byte bound each width is rounded up separately to whole
bytes. The question caps include the overflow flags.

| Messages | Bits per message, at most | Bytes per message, at most |
| --- | ---: | ---: |
| Two questions | 2,060,303 | 257,538 |
| Two answers | 1,268,503 | 158,563 |
| **Total per play** | **6,657,612** | **832,202** |

These are worst-case lengths. The accounting charges only transmitted indices.
[BinaryMessages.lean](../Connes/GapFormal/BinaryMessages.lean) characterizes both
costs by the existence of injective fixed-length encodings. The
[packet layout](../Connes/GapFormal/PacketLayout.lean) exhibits the overflow bit.
The following stronger statement in [ScalePrice.lean](../Connes/GapFormal/ScalePrice.lean)
records the 4,048 trials, the bound before the cap and the four tail terms.

```lean
theorem scale_price_trials :
    ∃ (X D : Type) (_ : Fintype X) (_ : Fintype D)
      (G : Game X X D D) (c : Signal.Codec ScalePrice.widths X D)
      (s : ScalePrice.Slot G c c),
      let C := s.packet 4048 2060302 1268503
      (G.pow 4048).qValue ≤ 4992542905/9998852543 ∧ C.coValue = 1 ∧
      C.qValue ≤ 4992542905/9998852543 + 4 * Real.exp (-(87/10)) ∧
      C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202
```

### Half gap in 566 kB

[HalfGap/Main.lean](../Connes/HalfGap/Main.lean) proves the smallest total communication in
this repository.

```lean
theorem half_gap_bytes :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499999/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^1424048 ∧ C.nY ≤ 2^1424048 ∧ C.nA ≤ 2^841480 ∧ C.nB ≤ 2^841480 ∧
      messageBits C ≤ 4531056 ∧ messageBytes C ≤ 566382
```

| Messages | Bits per message, at most | Bytes per message, at most |
| --- | ---: | ---: |
| Two questions | 1,424,048 | 178,006 |
| Two answers | 841,480 | 105,185 |
| **Total per play** | **4,531,056** | **566,382** |

The game is a 2,843-fold repetition, conditioned on both question lists and the replies they
require fitting fixed length budgets; `scalePriceGame` instead uses an overflow symbol. The proof
reuses the general parts of the 832 kB proof. Results of that proof that depend on the dimension
or the degree are restated for dimension 17 and degree 13, with some auxiliary lemmas, in namespace
`Dim17` ([Connes/HalfGap/Decoder](../Connes/HalfGap/Decoder)), and
[Names.lean](../Connes/HalfGap/Decoder/Names.lean) re-exports the earlier declarations that are used unchanged. The new
game and its cost are in [Connes/HalfGap/Game](../Connes/HalfGap/Game). The theorem states
existence and defines no named game.

```sh
lake build Connes.HalfGap.Main
lake env lean -j1 -s 65536 CheckHalfGap.lean
```

### Correlated repetition

[Correlated.lean](../Connes/GapFormal/Correlated.lean) proves a conditional theorem
for arbitrary comparison games. [Games.lean](../Connes/GapFormal/Games.lean)
defines `Comparison` by equality of finite labels and `Correlation` by a bound
on the correlation of centered real functions of the two questions.
[`Game.pow`](../LeanMipstar/ParRep/Pow.lean) takes independent copies of the
question pair and requires success on every coordinate.

```lean
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B]

theorem correlated_power (G : Game X Y A B) {ρ δ : ℝ} {h : ℕ}
    (cmp : Comparison G) (mc : Correlation G ρ)
    (hr : 0 ≤ ρ) (hr' : ρ < 1) (hd : 0 ≤ δ)
    (hq : G.qValue ≤ 1 - δ) (hc : G.coValue = 1) (hh : 0 < h) :
    (G.pow (2*h)).coValue = 1 ∧
    (G.pow (2*h)).qValue ≤ Real.exp (-(2*(h:ℝ)*δ/(3*(1+2/(1-ρ)))))
```

<details>
<summary>Additional statements checked with the communication results</summary>

The same build log and three axioms apply to the following statements.

[PacketLayout.lean](../Connes/GapFormal/PacketLayout.lean)

```lean
theorem scale_price_flagged :
    ∃ (X D : Type) (_ : Fintype X) (_ : Fintype D)
      (G : Game X X D D) (c : Signal.Codec ScalePrice.widths X D)
      (s : ScalePrice.Slot G c c),
      let C := s.packet 4048 2060302 1268503
      C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 ∧
      C.nX = C.nY ∧ C.nX ≤ 2^2060302 + 1 ∧ C.nA = 2^1268503 ∧ C.nB = 2^1268503 ∧
      ∃ E : Fin C.nX ↪ (Bool × (Fin 2060302 → Bool)),
        E (Fintype.equivFin (c.Packet 4048 2060302) none) = (true,fun _ => false) ∧
        ∀ x : Fin 4048 → X,
          (E (Fintype.equivFin (c.Packet 4048 2060302) (c.send 2060302 x))).1 = true ↔
          2060302 < ∑ i, ScalePrice.widths.ask (c.kind (x i))
```

[BinaryMessages.lean](../Connes/GapFormal/BinaryMessages.lean)

```lean
theorem messageBits_le_iff (C : CGame) (budget : ℕ) :
    messageBits C ≤ budget ↔
      ∃ x y a b : ℕ, x+y+a+b ≤ budget ∧
        Nonempty (Fin C.nX ↪ (Fin x → Bool)) ∧ Nonempty (Fin C.nY ↪ (Fin y → Bool)) ∧
        Nonempty (Fin C.nA ↪ (Fin a → Bool)) ∧ Nonempty (Fin C.nB ↪ (Fin b → Bool))

theorem messageBytes_le_iff (C : CGame) (budget : ℕ) :
    messageBytes C ≤ budget ↔
      ∃ x y a b : ℕ, x+y+a+b ≤ budget ∧
        Nonempty (Fin C.nX ↪ (Fin (8*x) → Bool)) ∧ Nonempty (Fin C.nY ↪ (Fin (8*y) → Bool)) ∧
        Nonempty (Fin C.nA ↪ (Fin (8*a) → Bool)) ∧ Nonempty (Fin C.nB ↪ (Fin (8*b) → Bool))
```

[CorrelatedProduct.lean](../Connes/GapFormal/CorrelatedProduct.lean)

```lean
theorem correlated_product {h : ℕ} {X Y A B : Fin (2*h) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]
    (G : ∀ i, Game (X i) (Y i) (A i) (B i)) {ρ δ : ℝ}
    (cmp : ∀ i, Comparison (G i)) (mc : ∀ i, Correlation (G i) ρ)
    (hr : 0 ≤ ρ) (hr' : ρ < 1) (hd : 0 ≤ δ)
    (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hc : ∀ i, (G i).coValue = 1) (hh : 0 < h) :
    (Independent.game G).coValue = 1 ∧
    (Independent.game G).qValue ≤ Real.exp (-(2*(h:ℝ)*δ/(3*(1+2/(1-ρ)))))
```

[ProductCode.lean](../Connes/GapFormal/ProductCode.lean)

```lean
theorem product_code {h : ℕ} {X Y A B : Fin (2*h) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]
    (G : ∀ i, Game (X i) (Y i) (A i) (B i)) {δ : ℝ}
    (cmp : ∀ i, Comparison (G i)) (hd : 0 ≤ δ)
    (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hc : ∀ i, (G i).coValue = 1) (hh : 0 < h) :
    (Independent.game (fun i => Law.half (G i))).coValue = 1 ∧
    (Independent.game (fun i => Law.half (G i))).qValue ≤ Real.exp (-(2*(h:ℝ)*δ/30))
```

[TicketBlock.lean](../Connes/GapFormal/TicketBlock.lean)

```lean
theorem ticket_product_start :
    (powerTable Connes.Dinur.Ticket.spec.game (2^281)).coValue = 1 ∧
    (powerTable Connes.Dinur.Ticket.spec.game (2^281)).qValue ≤ 1/80
```

[ProductSharp.lean](../Connes/GapFormal/ProductSharp.lean)

```lean
theorem product_code_sharp {X Y A B : Fin 15000 → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]
    (G : ∀ i, Game (X i) (Y i) (A i) (B i))
    (cmp : ∀ i, Comparison (G i))
    (hq : ∀ i, (G i).qValue ≤ 1 - (79/80)/1024)
    (hc : ∀ i, (G i).coValue = 1) :
    (Independent.game (fun i => Law.threeFifths (G i))).coValue = 1 ∧
    (Independent.game (fun i => Law.threeFifths (G i))).qValue ≤
      Real.exp (-(704/1000)) ∧
    (Independent.game (fun i => Law.threeFifths (G i))).qValue < 1/2
```

</details>
