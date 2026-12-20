import Connes.GapFormal.FactorsTests

/-! PRODUCT_CODE.md §2, correl.tex eq:correl. Uniform subset recurrence. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

variable {j : ℕ} {ι κ : Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {G : ∀ i, Game (X i) (Y i) (A i) (B i)} {ρ δ a : ℝ} (S : Play X Y A B ι κ)

/-- p_j in paper/power.tex. No postselection has been performed (eq:correl). -/
def chances (G : ∀ i, Game (X i) (Y i) (A i) (B i))
    (S : Play X Y A B ι κ) (j : ℕ) : ℝ := layer j (survive G S)

/-- The uniform layer of size zero has survival one (eq:correl). -/
lemma chances_zero (ht : ∀ i, (G i).total ≠ 0) : chances G S 0 = 1 :=
  (layer_zero _).trans (survive_empty G S ht)

/-- The final layer gives the actual product success (eq:correl). -/
lemma chances_all (G : ∀ i, Game (X i) (Y i) (A i) (B i)) :
    chances G S n = (game G).winProb S.corr :=
  (layer_all _).trans (survive_all G S)

/-- Layer survival decreases weakly as the layer size grows (eq:correl). -/
lemma chances_mono (G : ∀ i, Game (X i) (Y i) (A i) (B i)) : Antitone (chances G S) :=
  layer_antitone (survive_mono G S) (survive_nn S G)

/-- Layer survival is nonnegative (eq:correl). -/
lemma chances_nn (G : ∀ i, Game (X i) (Y i) (A i) (B i)) (j : ℕ) : 0 ≤ chances G S j :=
  div_nonneg (sum_nonneg fun T _ => survive_nn S G T) (Nat.cast_nonneg _)

variable [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]

/-- The sharp weighted rate from averaging the fixed-set result. The parameter a may be chosen
separately for every j and every strategy, after averaging (eq:correl). -/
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

#print axioms normalized_rate

end MIPStar.GapFormal.Independent
