import Connes.GapFormal.HarmonicNull

/-! costweighted.tex eq:deduct, the two-by-two positive form. -/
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


/-- k, g and j₀ at a=1.369 (eq:deduct). -/
def rateK : ℝ := 2000 / 1369
/-- Coefficient of the inverse trace cost (eq:deduct). -/
def rateG : ℝ := 738 / 1000
/-- Coefficient for the signed interaction correction (eq:deduct). -/
def rateJ : ℝ := rateG * (rateK - 1)
/-- Excess slope as a function of the sum of eigenvalue ratios (eq:deduct). -/
def slope (z : ℝ) := 1 + 2/z - rateK

/-- Evaluate a positive binary quadratic form on two vectors using their Gram data (eq:deduct). -/
lemma two_form {A B C P Q R : ℝ}
    (u : 0 ≤ A+C) (v : B^2 ≤ A*C) (p : 0 ≤ P) (q : 0 ≤ Q) (r : R^2 ≤ P*Q) :
    0 ≤ A*P+C*Q+2*B*R := by
  have a : 0 ≤ A := by
    by_contra! h
    have w : 0 < C := by linarith only [u,h]
    exact (mul_neg_of_neg_of_pos h w).not_ge ((sq_nonneg _).trans v)
  have c : 0 ≤ C := by
    by_contra! h
    have w : 0 < A := by linarith only [u,h]
    exact (mul_neg_of_pos_of_neg w h).not_ge ((sq_nonneg _).trans v)
  have t := mul_le_mul v r (sq_nonneg _) (mul_nonneg a c)
  have k : -(2*B*R) ≤ A*P+C*Q := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg a p) (mul_nonneg c q))
    linarith only [t,sq_nonneg (A*P-C*Q)]
  linarith only [k]

/-- The coefficient matrix for the chosen price has nonnegative trace (eq:deduct). -/
lemma rate_trace {u v : ℝ} (t : 2 ≤ u+v) :
    0 ≤ (rateG*u-slope (u+v)) + (rateG*v-slope (u+v)) := by
  have w : 2/(u+v) ≤ 1 := (div_le_iff₀ (by linarith only [t])).mpr (by linarith only [t])
  unfold rateG slope rateK
  linarith only [w,t]

#print axioms two_form
#print axioms rate_trace
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
