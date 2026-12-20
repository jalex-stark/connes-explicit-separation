import Connes.GapFormal.Subsets
import Connes.GapFormal.Tested

/-! Dinur/paper/correl.tex, eq:correl. Uniform j-subset probabilities are defined on
the original strategy. Uniformization uses one global entropy tangent. -/
noncomputable section
namespace MIPStar.GapFormal
open Finset
set_option maxHeartbeats 1200000

variable {n j : ℕ}

/-- Use concavity to bound the mean entropy on a layer (eq:correl). -/
lemma layer_entropy {f : Finset (Fin n) → ℝ} (hj : j ≤ n)
    (h : ∀ T, 0 ≤ f T) (hp : 0 < layer j f) :
    layer j (fun T => f T * (-Real.log (f T))) ≤ layer j f * (-Real.log (layer j f)) := by
  have hl : layer j (fun T => f T * (-Real.log (f T))) ≤
      layer j (fun T => layer j f - (Real.log (layer j f) + 1) * f T) := by
    apply layer_mono
    intro T _
    linarith only [scalar_tangent (h T) hp]
  rw [layer_sub, layer_const hj, layer_scale] at hl
  linarith only [hl]

variable {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {G : Game X Y A B} {ρ δ a : ℝ} (S : Play n X Y A B ι κ)

/-- p_j in paper/power.tex. No postselection has been performed (eq:correl). -/
def chances (G : Game X Y A B) (S : Play n X Y A B ι κ) (j : ℕ) : ℝ := layer j (survive G S)

/-- The initial layer has unit success probability (eq:correl). -/
lemma chances_zero (ht : G.total ≠ 0) : chances G S 0 = 1 :=
  (layer_zero _).trans (survive_empty G S ht)

/-- The last layer gives the joint strategy's score (eq:correl). -/
lemma chances_all (G : Game X Y A B) : chances G S n = (G.pow n).winProb S.corr :=
  (layer_all _).trans (survive_all G S)

/-- Average survival decreases as the number of tested positions grows (eq:correl). -/
lemma chances_mono (G : Game X Y A B) : Antitone (chances G S) :=
  layer_antitone (survive_mono G S) (survive_nn S G)

/-- Each layer has nonnegative average survival (eq:correl). -/
lemma chances_nn (G : Game X Y A B) (j : ℕ) : 0 ≤ chances G S j :=
  div_nonneg (sum_nonneg fun T _ => survive_nn S G T) (Nat.cast_nonneg _)

variable [Nonempty A] [Nonempty B]

/-- The sharp weighted rate from averaging the fixed-set result. The parameter a may be chosen
separately for every j and every strategy, after averaging (eq:correl). -/
theorem weighted_rate (cmp : Comparison G) (ht : G.total ≠ 0)
    (hq : G.qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : Correlation G ρ)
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
theorem normalized_rate (cmp : Comparison G) (ht : G.total ≠ 0)
    (hq : G.qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : Correlation G ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1) (hj : j < n)
    (hp : 0 < chances G S j) :
    a*(1-a)*δ ≤ (1-a)*(1 - chances G S (j+1) / chances G S j) +
      a * ((2/(1-ρ)) * (-Real.log (chances G S j)) / ((n:ℝ) - j)) := by
  have h := weighted_rate S cmp ht hq hd mc hr hu ha hb hj hp
  have ht' : 0 < (n:ℝ)-j := sub_pos.mpr (by exact_mod_cast hj)
  have hr' := sub_pos.mpr hu
  field_simp
  linarith only [h]

#print axioms normalized_rate
end MIPStar.GapFormal
