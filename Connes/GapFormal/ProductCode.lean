import Connes.GapFormal.LawValues

/-! PRODUCT_CODE.md §2. Change the question law and repeat in a fixed order. -/
namespace MIPStar.GapFormal

/-- Equal mixtures and a common finite gap suffice, without an initial correlation bound. Each
factor may have its own finite alphabets and may be used in either orientation (PRODUCT_CODE.md
§2, lem:correlated). -/
theorem product_code {h : ℕ} {X Y A B : Fin (2*h) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]
    (G : ∀ i, Game (X i) (Y i) (A i) (B i)) {δ : ℝ}
    (cmp : ∀ i, Comparison (G i)) (hd : 0 ≤ δ)
    (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hc : ∀ i, (G i).coValue = 1) (hh : 0 < h) :
    (Independent.game (fun i => Law.half (G i))).coValue = 1 ∧
    (Independent.game (fun i => Law.half (G i))).qValue ≤ Real.exp (-(2*(h:ℝ)*δ/30)) := by
  have ht := fun i => Connes.Amplify.nonzero_of_perfect (G i) (hc i)
  have k := correlated_product (fun i => Law.half (G i))
    (fun i => Law.compare _ (cmp i)) (fun i => Law.correlation _ (Law.unit _) (ht i))
    (by norm_num) (by norm_num) (div_nonneg hd (by norm_num))
    (fun i => Law.finite _ (ht i) (hq i)) (fun i => Law.perfect _ (hc i)) hh
  exact ⟨k.1,k.2.trans_eq (by congr 1; ring)⟩

#print axioms product_code
end MIPStar.GapFormal
