import Connes.GapFormal.LawMixture
import Connes.GapFormal.CorrelatedProduct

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
  let r : Set.Icc (0:ℝ) 1 := ⟨1/2,by norm_num,by norm_num⟩
  have b := fun i => Law.bounds (G i) r (cmp i) (hq i) (hc i)
  simp only [Law.half_eq]
  have k := correlated_product (fun i => Law.weighted (G i) r)
    (fun i => (b i).1) (fun i => (b i).2.1) r.2.1 (by norm_num [r])
    (mul_nonneg r.2.1 hd) (fun i => (b i).2.2.1) (fun i => (b i).2.2.2) hh
  exact ⟨k.1,k.2.trans_eq (by congr 1; dsimp [r]; ring)⟩

end MIPStar.GapFormal
