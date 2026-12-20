import Connes.GapFormal.RampPoint

/-! Integrating factor in Dinur/paper/costscaleprice.tex eq:scalederivative. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}

variable (h : ∀ z, 0 ≤ G z) {p q : ℝ → ℝ}

/-- Boundary term given by the weighted trace of the primitive (eq:scalederivative). -/
def boundary (p : ℝ → ℝ) (u : ℝ) :=
  -powerRatio * (radius u * tr (fc (h u) p))

/-- Derivative expression with the hard cutoff correction (eq:scalederivative). -/
def slope (q p : ℝ → ℝ) (Z : ℝ → Op ι) (u : ℝ) :=
  volumeWeight u * (powerRatio*tr (fc (h u) p) - tr (fc (h u) q * (G u-Z u)))

/-- The boundary term is continuous (eq:scalederivative). -/
lemma boundary_cont (c : Continuous G) (m : Continuous (fun z => radius z • G z))
    (r : Primitive p q) : Continuous (boundary h p) :=
  continuous_const.mul (poly_cont h c m r)

/-- The weighted primitive contributes no net endpoint term (eq:scalederivative). -/
lemma boundary_zero (p : ℝ → ℝ) : boundary h p 1 - boundary h p 0 = 0 := by
  simp [boundary,radius]

/-- Differentiate the boundary term on the interior of the scale interval (eq:scalederivative). -/
lemma boundary_diff (Z : ℝ → Op ι) (d : HasDerivWithinAt G
    (speed u • (G u - Z u)) (Ioi u) u) (a : 0 < u) (b : u < 1)
    (r : Primitive p q) :
    HasDerivWithinAt (boundary h p) (slope h q p Z u) (Ioi u) u := by
  apply (((dr a).hasDerivWithinAt.mul (poly_diff h d r)).const_mul
    (-powerRatio)).congr_deriv
  simp only [slope,Matrix.mul_smul,tr_smul]
  rw [show powerRatio = 5/37 by norm_num [powerRatio,t]]
  linear_combination (-5/37) * tr (fc (h u) q * (G u - Z u)) * rs a b

#print axioms boundary_diff
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice
