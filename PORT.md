# Additional Lean results

All files below belong to the existing Lake libraries. The default `Connes` target
builds their proofs. The check files at the repository root print the statements
and axiom sets. Each theorem listed here uses exactly `propext`, `Classical.choice`
and `Quot.sound`. The game and value definitions are the release's
[LeanMipstar.Game.Defs](LeanMipstar/Game/Defs.lean).

## Lower bounds

[CheckLowerBd.lean](CheckLowerBd.lean) checks the seven statements against explicit
types. The [build and check log](logs/port-lower.log) starts with no project
artifacts. The five-question certificate is included as Lean data in
[FiveData](Connes/LowerBd/FiveData.lean) and
[FiveTrees](Connes/LowerBd/FiveTrees.lean). The kernel checks the integer identities
during the build.

```sh
lake build Connes.LowerBd.Bits
lake env lean -j1 -s 65536 CheckLowerBd.lean
```

The following signatures are in `namespace MIPStar.LowerBd`.
The hypothesis `C.qValue < 1` allows an arbitrarily small positive gap.

[Ternary.lean](Connes/LowerBd/Ternary.lean) gives the following bounds for small question and answer alphabets.

```lean
theorem three_needs_four (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    (C.nX ≤ 3 → 4 ≤ C.nA) ∧ (C.nY ≤ 3 → 4 ≤ C.nB)

theorem small_answers_questions (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1)
    (ha : C.nA ≤ 3) (hb : C.nB ≤ 3) : 4 ≤ C.nX ∧ 4 ≤ C.nY
```

[Five.lean](Connes/LowerBd/Five.lean) treats binary answers on either side.

```lean
theorem binary_needs_six (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    (C.nA ≤ 2 → 6 ≤ C.nX) ∧ (C.nB ≤ 2 → 6 ≤ C.nY)

theorem three_two_six (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1)
    (ha : C.nA ≤ 3) (hb : C.nB ≤ 2) : 4 ≤ C.nX ∧ 6 ≤ C.nY
```

[Bits.lean](Connes/LowerBd/Bits.lean) distinguishes the product of alphabet sizes,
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

## Independent uniform questions

[Questions.lean](Connes/GapFormal/Questions.lean) closes the two intermediate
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

[CheckQuestions.lean](CheckQuestions.lean) checks the type and axioms.
See the [build and check log](logs/port-questions.log).

```sh
lake build Connes.GapFormal.Questions
lake env lean -j1 -s 65536 CheckQuestions.lean
```

The proof uses the public tensor construction and game definitions.
[Amplify.Power](Connes/Amplify/Power.lean) adds the product-correlation identities
to [Amplify.Product](Connes/Amplify/Product.lean). The new
[compactness proof](LeanMipstar/NPA/Correlations.lean) gives attainment of the
commuting value. [ParRep.Pow](LeanMipstar/ParRep/Pow.lean) defines independent
repetition. These support the same theorem names in `MIPStar` and
`MIPStar.Connes` as the development proofs.
