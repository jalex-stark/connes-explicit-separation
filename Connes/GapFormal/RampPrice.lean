import Connes.GapFormal.RampPenaltyShape

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Apply the secant inequality
with all hypotheses proved for the final decoder parameters. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter Penalty Channel.Fee
open Bill (t z keep gain powerRatio mult θ)
open scoped Topology
set_option maxHeartbeats 1400000

open Connes.Dinur Connes.Dinur.CutoffSlope

/-- The first-order equation and its derivative, on either open interval of
sec:scaleprice where the upper envelope of the second derivative is used. -/
lemma active_slope {x h : ℝ} (a : x ∈ Ioo (0:ℝ) 1)
    (e : (retained ∘ affine) x = f x h Penalty.fee)
    (d : HasDerivAt (retained ∘ affine) (df x h Penalty.fee) x) :
    AtPoint (potentialSlope (retained ∘ affine)) x h Penalty.fee := by
  have l : (0:ℝ) < 1/4 := by norm_num
  have r := potential_diff (weight_cont retained_cont.continuousOn l retained_zero) a
  have v := (d.add (r.const_mul powerRatio)).fun_div (hasDerivAt_id' x) a.1.ne'
  have k : powerRatio = 5/37 := by norm_num [powerRatio,t]
  refine ⟨_,_,potential_nonneg (Ioo_subset_Icc_self a),v,?_,?_⟩
  · rw [← e,← k,← potential_equation l retained_zero x]
  · rw [← k]
    simp only [potentialSlope,Pi.add_apply]
    have p := a.1
    field_simp
    ring

/-- Input on the part before the upper knot in sec:scaleprice. -/
lemma middle_active (x : ℝ) (h : x ∈ Ioo (1/2) (1-w)) :
    AtPoint (potentialSlope (retained ∘ affine)) x 0 Penalty.fee := by
  have a : x ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_trans (by norm_num) h.1,h.2.trans (by norm_num [w])⟩
  apply active_slope a (middle_value h)
  apply (active_cubics x).1.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h] with y hy using middle_value hy

/-- Input on the part after the upper knot in sec:scaleprice. -/
lemma upper_active (x : ℝ) (h : x ∈ Ioo (1-w) 1) :
    AtPoint (potentialSlope (retained ∘ affine)) x (rise x) Penalty.fee := by
  have a : x ∈ Ioo (0:ℝ) 1 := ⟨lt_trans (by norm_num [w]) h.1,h.2⟩
  apply active_slope a (upper_value h)
  apply (active_cubics x).2.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h] with y hy using upper_value hy

/-- The comparison of sec:scaleprice uses the actual integrated derivative
and all the rational bounds in CutoffPenalty and CutoffSecant. -/
theorem slope_price {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    gain - (123/100)*(1-x) ≤ potentialSlope (retained ∘ affine) x := by
  have k := CutoffSlope.penalty
    (slope_cont retained_cont.continuousOn (by norm_num : (0:ℝ) < 1/4) retained_zero)
    slope_nonneg endpoint_gain (by norm_num [gain])
    (by norm_num [CutoffSlope.base,Penalty.fee,mult,θ] : CutoffSlope.base ≤ Penalty.fee)
    middle_active upper_active hx
  rwa [show CutoffSlope.price = 123/100 by norm_num [CutoffSlope.price]] at k

#print axioms active_slope
#print axioms middle_active
#print axioms upper_active
#print axioms slope_price
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
