import Connes.GapFormal.RampKernel

/-! Three scalar bounds underlying costramp.tex eq:rampdist. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

variable {x y u : ℝ}

open Bill

/-- The mixed moment of nonnegative coordinates is nonnegative (eq:rampdist). -/
lemma mixed_nn (x y : ℝ) : 0 ≤ mixed x y :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hu =>
    mul_nonneg (weight_nn hu) (mul_nonneg (wave_nn ..) (wave_nn ..))

/-- Bound the ramp distance by the sum of the two unmixed costs (eq:rampdist). -/
lemma simple (p : 0 ≤ x) (q : 0 ≤ y) : metric x y ≤ (x^10+y^10)/t := by
  rw [metric,div_le_iff₀ spos,same p,same q]
  unfold scale t
  linarith only [mixed_nn x y]

/-- Prove both distance inequalities for ordered coordinates (eq:rampdist). -/
lemma ordered (p : 0 ≤ y) (h : y ≤ x) :
    metric x y ≤ (x^5-y^5)^2 ∧ 2*(x^10+y^10)*metric x y ≤ (x^10-y^10)^2 := by
  rcases le_or_gt (metric x y) 0 with a|a
  · exact ⟨a.trans (sq_nonneg _),
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) a).trans (sq_nonneg _)⟩
  have l : 0 < x := by
    rcases (p.trans h).eq_or_lt with e|e
    · have b : y = 0 := by linarith
      simp [← e,b,metric,two_mul] at a
    exact e
  have u := poly p h l
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 4*x^10 by positivity)
    have f : (x^5+y^5)^2 ≤ 4*x^10 := by
      have g := pow_le_pow_left₀ p h 5
      nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ x^5+y^5)
        (show x^5+y^5 ≤ 2*x^5 by linarith) 2]
    exact u.trans (by
      convert mul_le_mul_of_nonneg_right f (sq_nonneg (x^5-y^5)) using 1
      ring)
  exact le_trans (mul_le_mul_of_nonneg_right
    (by linarith [pow_le_pow_left₀ p h 10] : 2*(x^10+y^10) ≤ 4*x^10) a.le) u

/-- Remove the ordering by symmetry in both distance inequalities (eq:rampdist). -/
theorem bounds (p : 0 ≤ x) (q : 0 ≤ y) :
    metric x y ≤ (x^5-y^5)^2 ∧ 2*(x^10+y^10)*metric x y ≤ (x^10-y^10)^2 := by
  rcases le_total y x with a|a
  · exact ordered q a
  rw [commute,sub_sq_comm (x^5),sub_sq_comm (x^10),add_comm]
  exact ordered p a

#print axioms simple
#print axioms bounds
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
