import Connes.GapFormal.Recurrence

/-! Dinur/paper/correl.tex, eq:correl. Choosing a between two amplitude ratios
avoids dividing by a vanishing rejection probability. -/
noncomputable section
namespace MIPStar.GapFormal
open Real
set_option maxHeartbeats 1000000

/-- The family of weighted inequalities implies the sum-of-roots estimate, even when one or both
right-hand terms vanish (eq:correl). -/
lemma roots {δ r t : ℝ} (hd : 0 ≤ δ) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 → a*(1-a)*δ ≤ (1-a)*r + a*t) :
    √δ ≤ √r + √t := by
  by_contra! bad
  have ur := Real.sqrt_nonneg r
  have ut := Real.sqrt_nonneg t
  have hδ : 0 < √δ := by linarith
  have hgap : √r / √δ < 1 - √t / √δ := by
    field_simp
    linarith
  obtain ⟨a, hl, hu⟩ := exists_between hgap
  have ha := (div_nonneg ur hδ.le).trans_lt hl
  have hb := hu.trans_le (sub_le_self _ (div_nonneg ut hδ.le))
  have l : √r < a * √δ := (div_lt_iff₀ hδ).mp hl
  have u : √t < (1-a) * √δ := (div_lt_iff₀ hδ).mp (by linarith only [hu])
  have er := pow_lt_pow_left₀ l ur (show (2:ℕ) ≠ 0 by decide)
  have et := pow_lt_pow_left₀ u ut (show (2:ℕ) ≠ 0 by decide)
  rw [Real.sq_sqrt hr, mul_pow, Real.sq_sqrt hd] at er
  rw [Real.sq_sqrt ht, mul_pow, Real.sq_sqrt hd] at et
  linarith only [h a ha hb.le, mul_lt_mul_of_pos_left er (sub_pos.mpr hb),
    mul_lt_mul_of_pos_left et ha]

variable {n j : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty A] [Nonempty B] {G : Game X Y A B} {ρ δ : ℝ} (S : Play n X Y A B ι κ)

/-- The sharp unsquared recurrence of eq:correl, for the actual uniform-set
probabilities of any finite strategy of any length. -/
theorem correlated_step (cmp : Comparison G) (ht : G.total ≠ 0)
    (hq : G.qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : Correlation G ρ)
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

#print axioms correlated_step
end MIPStar.GapFormal
