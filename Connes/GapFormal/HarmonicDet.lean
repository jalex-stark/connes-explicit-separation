import Connes.GapFormal.HarmonicQuadratic

/-! costweighted.tex eq:deduct. Exact nonnegative determinant at the paper’s rational price. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage


namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Real
variable {x y c : ℝ}


/-- Verify the determinant condition for the weighted quadratic estimate (eq:deduct). -/
lemma rate_det {u v : ℝ} (t : 2 ≤ u+v) (w : u*v = 1) :
    (slope (u+v)-rateJ)^2 ≤ (rateG*u-slope (u+v)) * (rateG*v-slope (u+v)) := by
  rw [← sub_nonneg,show ∀ r : ℝ, (rateG*u-r)*(rateG*v-r)-(r-rateJ)^2 =
    rateG^2*(u*v)-rateG*(u+v)*r+2*r*rateJ-rateJ^2 by intro; ring,w]
  generalize u+v = z at *
  have h : 0 < z := by linarith only [t]
  have e : z*(rateG^2*1-rateG*z*slope z+2*slope z*rateJ-rateJ^2) =
      rateJ*(z-2)^2 := by
    unfold slope rateJ
    field_simp
    unfold rateK rateG
    ring
  apply nonneg_of_mul_nonneg_right _ h
  rw [e]
  exact mul_nonneg (by norm_num [rateJ,rateG,rateK]) (sq_nonneg _)

/-- The two spectral ratios are reciprocal and their sum is at least two (eq:deduct). -/
lemma ratio_eq (p : 0 < x) (q : 0 < y) :
    x⁻¹*y*(x*y⁻¹) = 1 ∧ 2 ≤ x⁻¹*y+x*y⁻¹ := by
  constructor
  · field_simp
  · field_simp
    linarith only [sq_nonneg (x-y)]

/-- Express harmonic distance through the slope of the ratio sum (eq:deduct). -/
lemma rate_gap (p : 0 < x) (q : 0 < y) :
    gap x y = (rateK + slope (x⁻¹*y+x*y⁻¹))*(x-y)^2 := by
  have r : rateK + slope (x⁻¹*y+x*y⁻¹) = (x+y)^2/(x^2+y^2) := by
    unfold slope
    field_simp
    ring
  rw [r,div_mul_eq_mul_div]
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm,gap_eq]
  ring

#print axioms rate_det
#print axioms rate_gap
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
