import Connes.GapFormal.FactorsTests
import Connes.GapFormal.Sharp

/-! PRODUCT_CODE.md §2, correl.tex eq:correl. Uniform subset recurrence. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {n : ℕ} {X Y A B : Fin n → Type}

section
variable {j : ℕ} {ι κ : Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {G : ∀ i, Game (X i) (Y i) (A i) (B i)} {ρ δ a : ℝ} (S : Play X Y A B ι κ)

/-- p_j in paper/power.tex. No postselection has been performed. -/
def chances (G : ∀ i, Game (X i) (Y i) (A i) (B i))
    (S : Play X Y A B ι κ) (j : ℕ) : ℝ := layer j (survive G S)

/-- The uniform layer of size zero has survival one. -/
lemma chances_zero (ht : ∀ i, (G i).total ≠ 0) : chances G S 0 = 1 :=
  (layer_zero _).trans (survive_empty G S ht)

/-- The final layer gives the actual product success. -/
lemma chances_all (G : ∀ i, Game (X i) (Y i) (A i) (B i)) :
    chances G S n = (game G).winProb S.corr :=
  (layer_all _).trans (survive_all G S)

/-- Layer survival decreases weakly as the layer size grows (eq:correl). -/
lemma chances_mono (G : ∀ i, Game (X i) (Y i) (A i) (B i)) : Antitone (chances G S) :=
  layer_antitone (survive_mono G S) (survive_nn S G)

variable [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]

/-- The sharp weighted rate from averaging the fixed-set result. The parameter a may be chosen
separately for every j and every strategy, after averaging. -/
theorem weighted_rate (cmp : ∀ i, Comparison (G i)) (ht : ∀ i, (G i).total ≠ 0)
    (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : ∀ i, Correlation (G i) ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1) (hj : j < n)
    (hp : 0 < chances G S j) :
    (1-ρ) * (a*(1-a)*δ * ((n:ℝ)-j) * chances G S j -
      (1-a) * (((n:ℝ)-j) * (chances G S j - chances G S (j+1)))) ≤
    a * (2 * (chances G S j * (-Real.log (chances G S j)))) := by
  let f := survive G S
  have h : layer j (fun T => (1-ρ) * (a*(1-a)*δ * ((n:ℝ)-j) * f T -
      (1-a) * ∑ i ∈ Tᶜ, (f T - f (insert i T)))) ≤
      layer j (fun T => a * (2 * (f T * (-Real.log (f T))))) := by
    refine layer_mono fun T hT => ?_
    have hstep := tested S cmp ht hq hd mc hr hu ha hb T
    rw [compl_size hT, mul_assoc 2] at hstep
    exact hstep
  rw [layer_scale, layer_sub, layer_scale, layer_scale, layer_drop hj, layer_scale,
    layer_scale] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (layer_entropy hj.le (survive_nn S G) hp) (by norm_num)) ha.le)

/-- eq:correl before choosing the weights in Cauchy's inequality. -/
theorem normalized_rate (cmp : ∀ i, Comparison (G i)) (ht : ∀ i, (G i).total ≠ 0)
    (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : ∀ i, Correlation (G i) ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1) (hj : j < n)
    (hp : 0 < chances G S j) :
    a*(1-a)*δ ≤ (1-a)*(1 - chances G S (j+1) / chances G S j) +
      a * ((2/(1-ρ)) * (-Real.log (chances G S j)) / ((n:ℝ) - j)) := by
  have h := weighted_rate S cmp ht hq hd mc hr hu ha hb hj hp
  have ht' : 0 < (n:ℝ)-j := sub_pos.mpr (by exact_mod_cast hj)
  have hr' := sub_pos.mpr hu
  field_simp
  linarith only [h]

end

/-! PRODUCT_CODE.md §2, correl.tex eq:correl. Unsquared recurrence for distinct factors. -/
section
open Real

variable {j : ℕ} {ι κ : Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)] {G : ∀ i, Game (X i) (Y i) (A i)
  (B i)} {ρ δ : ℝ} (S : Play X Y A B ι κ)

/-- The sharp unsquared recurrence of eq:correl, for the actual uniform-set
probabilities of any finite strategy of any length. -/
theorem correlated_step (cmp : ∀ i, Comparison (G i)) (ht : ∀ i, (G i).total ≠ 0)
    (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : ∀ i, Correlation (G i) ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (hj : j < n) (hp : 0 < chances G S j) :
    √δ ≤ √(1 - chances G S (j+1) / chances G S j) +
      √((2/(1-ρ)) * (-Real.log (chances G S j)) / ((n:ℝ) - j)) := by
  have he := (chances_mono S G (Nat.zero_le j)).trans_eq (chances_zero S ht)
  have hv : 0 ≤ -Real.log (chances G S j) := neg_nonneg.mpr (Real.log_nonpos hp.le he)
  have hj' : (j:ℝ) < n := by exact_mod_cast hj
  apply roots hd
  · exact sub_nonneg.mpr ((div_le_one hp).mpr (chances_mono S G (Nat.le_succ _)))
  · exact div_nonneg (mul_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr hu.le)) hv)
      (sub_nonneg.mpr hj'.le)
  exact fun _ ha hb => normalized_rate S cmp ht hq hd mc hr hu ha hb hj hp

end

/-! PRODUCT_CODE.md §2. Optimize the common scalar only after averaging the exposure. -/
section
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

end

end MIPStar.GapFormal.Independent
