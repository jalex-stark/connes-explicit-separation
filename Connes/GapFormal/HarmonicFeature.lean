import Connes.GapFormal.PointPayment
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! costflow.tex and costblock.tex eq:embedded. A change of variable
makes the exponential Gram representation continuous on a compact interval
for any finite list of eigenvalues, including zero. -/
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

open MeasureTheory Set

/-- Harmonic overlap coefficient for a pair of eigenvalues (eq:embedded). -/
def coeff (x y : ℝ) := 2*x*y/(x^2+y^2)

/-- Power function realizing the overlap coefficient by integration (eq:embedded). -/
def feature (c x s : ℝ) := √(2*c) * x * max s 0 ^ (c*x^2-1/2)

/-- Exclude negative exponents at nonzero coordinates by choosing a common scale (eq:embedded). -/
def Safe (c x : ℝ) : Prop := x = 0 ∨ 1 ≤ c*x^2

/-- The feature is nonnegative on nonnegative inputs (eq:embedded). -/
lemma feature_nn (h : 0 ≤ x) (s : ℝ) : 0 ≤ feature c x s :=
  mul_nonneg (mul_nonneg (sqrt_nonneg _) h) (rpow_nonneg (le_max_right _ _) _)

/-- The scaled feature extends continuously to the endpoints (eq:embedded). -/
lemma feature_cont (a : Safe c x) : Continuous (feature c x) := by
  rcases a with e|e
  · rw [e,show feature c 0 = (fun _ => 0) by ext; simp [feature]]
    exact continuous_const
  have h := continuous_rpow_const (by linarith only [e] : 0 ≤ c*x^2-1/2)
  exact continuous_const.mul (h.comp (continuous_id.max continuous_const))

/-- Compute the integral of two feature functions at nonzero coordinates (eq:embedded). -/
lemma model (p : 0 < c) (a : 1 ≤ c*x^2) (b : 1 ≤ c*y^2) :
    (∫ s in (0:ℝ)..1, feature c x s * feature c y s) = coeff x y := by
  have e : 0 < c*(x^2+y^2) := by linarith only [a,b]
  have m : (∫ s in (0:ℝ)..1, feature c x s * feature c y s) =
      ∫ s in (0:ℝ)..1, 2*c*x*y*s^(c*(x^2+y^2)-1) := by
    apply intervalIntegral.integral_congr
    intro s h
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at h
    simp only [feature,max_eq_left h.1]
    rw [show c*(x^2+y^2)-1 = (c*x^2-1/2)+(c*y^2-1/2) by ring,
      rpow_add_of_nonneg h.1 (by linarith) (by linarith)]
    have g := sq_sqrt (by positivity : 0 ≤ 2*c)
    linear_combination x*y*s^(c*x^2-1/2)*s^(c*y^2-1/2) * g
  rw [m,intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith)),
    sub_add_cancel,one_rpow,zero_rpow e.ne',sub_zero,coeff]
  have d : 0 < x^2+y^2 := pos_of_mul_pos_right e p.le
  field_simp

#print axioms model
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
