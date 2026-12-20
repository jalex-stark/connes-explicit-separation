import Connes.GapFormal.RampEndpoint
import Connes.Dinur.CutoffPenalty

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Nonnegativity of the
retained slope for the three-piece derivative estimate of sec:scaleprice. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter Bill Penalty Channel.Fee
open scoped Topology
set_option maxHeartbeats 1400000

open Connes.Dinur

/-- Positivity of the last branch in sec:scaleprice, including the quadratic
deduction. The positive quadratic term alone more than covers the deduction. -/
lemma high_nonneg {y : ℝ} (a : 1-keep ≤ y) (b : y ≤ 1) : 0 ≤ Penalty.high y := by
  have h : 0 ≤ y := by norm_num [keep] at a; linarith only [a]
  have k : (1-keep)^2 ≤ y^2 := pow_le_pow_left₀ (by norm_num [keep]) a 2
  have e : (y-1+keep)^2 ≤ keep^2 :=
    pow_le_pow_left₀ (by linarith only [a]) (by linarith only [b]) 2
  unfold Penalty.high mid baseFee z Penalty.fee mult θ
  unfold keep at k e ⊢
  linarith only [k,e,pow_nonneg h 3]

/-- All four pieces have nonnegative reward in eq:scalederivative. -/
lemma penalty_nonneg {x : ℝ} (a : x ≤ 1) : 0 ≤ (retained ∘ affine) x := by
  have b : affine x ≤ 1 := by unfold affine β; linarith only [a]
  rw [Function.comp_apply,retained]
  split
  · exact le_rfl
  split
  · unfold low baseFee
    positivity
  next h =>
    split
    · have p := le_of_not_ge h
      unfold mid baseFee z
      norm_num
      positivity
    next v => exact high_nonneg (le_of_not_ge v) b

/-- Positivity of the integrating-factor integral in eq:scalederivative. -/
lemma potential_nonneg {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    0 ≤ potential (retained ∘ affine) x := by
  refine mul_nonneg (Real.rpow_nonneg h.1 _) (intervalIntegral.integral_nonneg h.1 ?_)
  intro u hu
  exact mul_nonneg (penalty_nonneg (hu.2.trans h.2)) (Real.rpow_nonneg hu.1 _)

/-- Nonnegativity on the entire interval, including the short part omitted in
the Bernstein checks of CutoffSlope.penalty. -/
lemma slope_nonneg (x : ℝ) (h : x ∈ Icc (0:ℝ) 1) :
    0 ≤ potentialSlope (retained ∘ affine) x := by
  exact div_nonneg (add_nonneg (penalty_nonneg h.2)
    (mul_nonneg (by norm_num [powerRatio,t]) (potential_nonneg h))) h.1

#print axioms penalty_nonneg
#print axioms slope_nonneg
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
