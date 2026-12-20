import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar end of the closed trial. The normalized cube estimate is required
only at positive mass. The score statement also handles zero mass.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeClosed

/-- Combined coefficient for consistency and the first character path. -/
def price (e c β : ℝ) : ℝ := (1 + 4 * Real.sqrt 2) * e + c / Real.sqrt (1-β)

variable {P v β e c d l s : ℝ}

theorem cube_charge (hp : 0 < P) (hq : P ≤ 1) (hb : β < 1) (hc : 0 ≤ c)
    (h : d ≤ c^2 * ((1-P) / (P * (1-β)))) :
    Real.sqrt P * Real.sqrt d ≤ c / Real.sqrt (1-β) * Real.sqrt (1-P) := by
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc, Real.sqrt_div (sub_nonneg.mpr hq),
    Real.sqrt_mul hp.le]
  have hp' := Real.sqrt_pos.mpr hp
  have hb' := Real.sqrt_pos.mpr (sub_pos.mpr hb)
  field_simp

theorem charge_of_cross (hp : 0 < P) (hq : P ≤ 1) (hb : β < 1) (hc : 0 ≤ c)
    (hcross : Real.sqrt (1-v) ≤ Real.sqrt l + Real.sqrt d)
    (hl : Real.sqrt P * Real.sqrt l ≤ (1 + 4 * Real.sqrt 2) * e * Real.sqrt (1-P))
    (hd : d ≤ c^2 * ((1-P) / (P * (1-β)))) :
    Real.sqrt ((1-v)*P) ≤ price e c β * Real.sqrt (1-P) := by
  rw [mul_comm (1-v) P, Real.sqrt_mul hp.le, price, add_mul]
  refine (mul_le_mul_of_nonneg_left hcross (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add hl (cube_charge hp hq hb hc hd)

/-- The numerator and denominator use the same coefficient. -/
theorem score_bound (hs : s ≤ P) (hp : 0 ≤ P) (hq : P ≤ 1) (hv : v < 1)
    (h : 0 < P → Real.sqrt ((1-v)*P) ≤ c * Real.sqrt (1-P)) :
    s ≤ c^2 / (1-v + c^2) := by
  have hv' : 0 < 1-v := sub_pos.mpr hv
  have hden : 0 < 1-v + c^2 := by positivity
  refine hs.trans ?_
  rcases hp.eq_or_lt with he | hp'
  · rw [← he]
    exact div_nonneg (sq_nonneg _) hden.le
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h hp') 2
  rw [Real.sq_sqrt (mul_nonneg hv'.le hp), mul_pow, Real.sq_sqrt (sub_nonneg.mpr hq)] at h2
  exact (le_div_iff₀ hden).mpr (by linarith only [h2])

/-- Uniform coefficient version, allowing slack in the combined price. -/
theorem score_of_price {C : ℝ} (hs : s ≤ P) (hp : 0 ≤ P) (hq : P ≤ 1) (hv : v < 1)
    (h : 0 < P → Real.sqrt ((1-v)*P) ≤ price e c β * Real.sqrt (1-P))
    (hC : price e c β ≤ C) :
    s ≤ C^2 / (1-v + C^2) :=
  score_bound hs hp hq hv fun hp' =>
    (h hp').trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))

#print axioms cube_charge
#print axioms charge_of_cross
#print axioms score_bound
#print axioms score_of_price
end MIPStar.Connes.Dinur.BridgeClosed
