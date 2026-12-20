import Connes.GapFormal.RampPenaltySign

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. The active smooth branches
have the values and derivatives in CutoffSlope.penalty. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter Penalty Channel.Fee
open Bill (t z keep gain powerRatio mult θ)
open scoped Topology
set_option maxHeartbeats 1400000

open Connes.Dinur.CutoffSlope

/-- Above one half and before the upper knot in sec:scaleprice, the middle
cubic applies and the deduction is zero. -/
lemma middle_value {x : ℝ} (h : x ∈ Ioo (1/2) (1-w)) :
    (retained ∘ affine) x = f x 0 Penalty.fee := by
  have a : 0 < affine x := by unfold affine β; linarith only [h.1]
  have b : 0 < sideFee := by norm_num [sideFee,z,lam]
  have e : affine x ≤ 1-keep := by
    have c := h.2
    unfold w at c
    unfold affine β keep
    linarith only [c]
  rw [Function.comp_apply,retained,if_neg (by linarith only [a,b] : ¬ affine x ≤ -sideFee),
    if_neg a.not_ge,if_pos e]
  unfold mid affine β z baseFee f Y
  ring

/-- Above the knot in sec:scaleprice, the multiplier applies to the entire
excess of the shifted variable. -/
lemma upper_value {x : ℝ} (h : x ∈ Ioo (1-w) 1) :
    (retained ∘ affine) x = f x (rise x) Penalty.fee := by
  have e : 1-keep < affine x := by
    have c := h.1
    unfold w at c
    unfold affine β keep
    linarith only [c]
  have a : 0 < affine x := lt_trans (by norm_num [keep]) e
  have b : 0 < sideFee := by norm_num [sideFee,z,lam]
  rw [Function.comp_apply,retained,if_neg (by linarith only [a,b] : ¬ affine x ≤ -sideFee),
    if_neg a.not_ge,if_neg e.not_ge]
  unfold high mid affine β z keep baseFee f rise Y
  ring

/-- Differentiate the two active polynomials of sec:scaleprice. The shifting
term is either identically zero or has derivative β. -/
lemma active_cubics (x : ℝ) :
    HasDerivAt (fun u => f u 0 Penalty.fee) (df x 0 Penalty.fee) x ∧
    HasDerivAt (fun u => f u (rise u) Penalty.fee) (df x (rise x) Penalty.fee) x := by
  have y : HasDerivAt Y 1.977 x := by
    simpa only [mul_one] using
      (((hasDerivAt_id' x).const_mul 1.977).const_add (1-1.977))
  have m := ((((y.fun_pow 2).const_mul 0.274).div_const 2).const_add 0.0181).add
    (((y.fun_pow 3).const_mul 0.726).div_const 3)
  have r : HasDerivAt rise 1.977 x := (y.sub_const 1).add_const 0.122
  constructor
  · apply (m.sub_const (Penalty.fee*(0:ℝ)^2)).congr_deriv
    unfold df
    norm_num
    ring
  · apply (m.sub ((r.fun_pow 2).const_mul Penalty.fee)).congr_deriv
    unfold df
    norm_num
    ring

#print axioms middle_value
#print axioms upper_value
#print axioms active_cubics
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
