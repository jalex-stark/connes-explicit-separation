import Connes.GapFormal.FactorsSound

/-! PRODUCT_CODE.md §2. A schedule may include both orientations of any game. -/
namespace MIPStar.GapFormal

/-- The correlated repetition bound for a fixed family of independent factors, with arbitrary
question laws and alphabet sizes at each coordinate (PRODUCT_CODE.md §2, lem:correlated). -/
theorem correlated_product {h : ℕ} {X Y A B : Fin (2*h) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]
    (G : ∀ i, Game (X i) (Y i) (A i) (B i)) {ρ δ : ℝ}
    (cmp : ∀ i, Comparison (G i)) (mc : ∀ i, Correlation (G i) ρ)
    (hr : 0 ≤ ρ) (hr' : ρ < 1) (hd : 0 ≤ δ)
    (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hc : ∀ i, (G i).coValue = 1) (hh : 0 < h) :
    (Independent.game G).coValue = 1 ∧
    (Independent.game G).qValue ≤ Real.exp (-(2*(h:ℝ)*δ/(3*(1+2/(1-ρ))))) :=
  ⟨Independent.perfect G hc,Independent.sound G cmp mc hr hr' hd hq
    (fun i => Connes.Amplify.nonzero_of_perfect (G i) (hc i)) hh⟩

#print axioms correlated_product
end MIPStar.GapFormal
