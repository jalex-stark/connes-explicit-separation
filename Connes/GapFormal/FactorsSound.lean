import Connes.GapFormal.FactorsSharp

/-! PRODUCT_CODE.md §2. Optimize the common scalar only after averaging the exposure. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Connes.Dinur
/-- Choose the Cauchy weight that yields the elementary product exponent (PRODUCT_CODE.md §2). -/
private lemma choose_weight {γ δ r k : ℝ} (hg : 0 < γ)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 → a*(1-a)*δ ≤ (1-a)*r + a*(γ*k)) :
    3*δ/(1+γ) ≤ 3*(r+k) := by
  have h₁ : 0 < 1+γ := by positivity
  have ha : 1/(1+γ) ≤ 1 := (div_le_one h₁).mpr (by linarith)
  have hw := h (1/(1+γ)) (by positivity) ha
  have e : 1-1/(1+γ) = γ/(1+γ) := by field_simp; ring
  rw [e] at hw
  field_simp at hw ⊢
  linarith only [hw]

/-- Any joint finite play satisfies the same exponent, even with distinct factors
(PRODUCT_CODE.md §2). -/
theorem sound {h : ℕ} {X Y A B : Fin (2*h) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]
    (G : ∀ i, Game (X i) (Y i) (A i) (B i)) {ρ δ : ℝ}
    (cmp : ∀ i, Comparison (G i)) (mc : ∀ i, Correlation (G i) ρ)
    (hr : 0 ≤ ρ) (hr' : ρ < 1) (hd : 0 ≤ δ)
    (hq : ∀ i, (G i).qValue ≤ 1 - δ) (ht : ∀ i, (G i).total ≠ 0) (hh : 0 < h) :
    (game G).qValue ≤ Real.exp (-(2*(h:ℝ)*δ/(3*(1+2/(1-ρ))))) := by
  have hg : 0 < 2/(1-ρ) := div_pos (by norm_num) (sub_pos.mpr hr')
  have he : 0 ≤ 3*δ/(1+2/(1-ρ)) := by positivity
  refine Game.qValue_le _ (Real.exp_pos _).le ?_
  intro ι κ _ _ _ _ S
  rw [← chances_all]
  have e : 2*(h:ℝ)*δ/(3*(1+2/(1-ρ))) = 2*h*(3*δ/(1+2/(1-ρ)))/9 := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [e]
  apply Power.repeated hh he (chances_zero S ht) (chances_mono S G)
  intro j hj hp
  apply choose_weight hg
  intro a ha hb
  have hp' := hp.trans_le (chances_mono S G (Nat.le_succ j))
  have step := normalized_rate S cmp ht hq hd mc hr hr' ha hb (by omega : j < 2*h) hp'
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] at step
  exact step

#print axioms sound
end MIPStar.GapFormal.Independent
