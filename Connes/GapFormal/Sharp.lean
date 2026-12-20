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
end MIPStar.GapFormal
