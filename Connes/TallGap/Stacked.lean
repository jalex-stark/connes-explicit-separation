module

public import Connes.TallGap.Amount
public import Connes.Quota.Combine
public import Connes.HalfStack.Dimension
public import Connes.HalfStack.Interface

@[expose] public section
/-! The actual coverage deficit controls the normalization ratio.
Apply the repaired scalar gap criterion at the chosen test scale. -/
namespace MIPStar.Connes.TallGap

open ThomGame.Analysis Matrix Finset
open HalfStack (Stage Stacked covered upper threshold_coverage)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n m j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e b Y D g : ℝ}
variable {c : Channel U β} {s : Aperture.Seed c n γ ν}
variable [NeZero d] (r : Stage s j a e)

theorem dimension (hg : 0 < γ) (hj : j ≤ 7) (C : Stack.Column U r.P m) :
    (1-21*γ)*(d:ℝ) ≤ m := by
  have ht := threshold_coverage C.T (show (0:ℝ) < 1/4 by norm_num) le_rfl
  rw [C.gram] at ht
  exact Stack.dimension_lower
    (matrixThresholdPolar_partialIsometry C.T (show (0:ℝ) < 1/4 by norm_num))
    (by linarith only [ht,covered r hg hj,hg])

end MIPStar.Connes.TallGap
