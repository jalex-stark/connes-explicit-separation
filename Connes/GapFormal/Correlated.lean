import Connes.GapFormal.Sharp

/-! Dinur/paper/correl.tex, lem:correlated. The finite theorem takes only the original
game hypotheses. The bound holds for joint strategies with arbitrary finite dimensions. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur
set_option maxHeartbeats 1200000

/-- Choose the weight giving the elementary exponent by Cauchy's inequality (lem:correlated). -/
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

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B]

/-- Finite soundness of independent correlated repetition. No perfect strategy, uniformity, or
attainment of the original finite value is assumed (lem:correlated). -/
theorem correlated_qValue (G : Game X Y A B) {ρ δ : ℝ} {h : ℕ}
    (cmp : Comparison G) (mc : Correlation G ρ)
    (hr : 0 ≤ ρ) (hr' : ρ < 1) (hd : 0 ≤ δ)
    (hq : G.qValue ≤ 1 - δ) (ht : G.total ≠ 0) (hh : 0 < h) :
    (G.pow (2*h)).qValue ≤ Real.exp (-(2*(h:ℝ)*δ/(3*(1+2/(1-ρ))))) := by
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

/-- Target 1. Dinur/paper/correl.tex, lem:correlated and paper/game.tex.
The repeated game is Game.pow, on independent copies of the possibly dependent pair. -/
theorem correlated_power (G : Game X Y A B) {ρ δ : ℝ} {h : ℕ}
    (cmp : Comparison G) (mc : Correlation G ρ)
    (hr : 0 ≤ ρ) (hr' : ρ < 1) (hd : 0 ≤ δ)
    (hq : G.qValue ≤ 1 - δ) (hc : G.coValue = 1) (hh : 0 < h) :
    (G.pow (2*h)).coValue = 1 ∧
    (G.pow (2*h)).qValue ≤ Real.exp (-(2*(h:ℝ)*δ/(3*(1+2/(1-ρ))))) :=
  ⟨perfect_power G hc _, correlated_qValue G cmp mc hr hr' hd hq
    (Connes.Amplify.nonzero_of_perfect G hc) hh⟩

/-- Free comparison games recover the denominator nine of paper/power.tex, thm:rate. -/
theorem free_power (G : Game X Y A B) {δ : ℝ} {h : ℕ}
    (cmp : Comparison G) (p : X → ℝ) (q : Y → ℝ)
    (hp : ∑ x, p x = 1) (hy : ∑ y, q y = 1) (free : ∀ x y, G.μ x y = p x * q y)
    (hd : 0 ≤ δ) (hq : G.qValue ≤ 1 - δ) (hc : G.coValue = 1) (hh : 0 < h) :
    (G.pow (2*h)).coValue = 1 ∧
    (G.pow (2*h)).qValue ≤ Real.exp (-(2*(h:ℝ)*δ/9)) := by
  have H := correlated_power G cmp (correlation_product G p q hp hy free)
    le_rfl zero_lt_one hd hq hc hh
  norm_num at H
  exact H

#print axioms correlated_qValue
#print axioms correlated_power
#print axioms free_power
end MIPStar.GapFormal
