import Connes.HalfStack.Dimension
import Deprecated.Connes.HalfStack.Stage
import Deprecated.Connes.Stack.Final

/-! Declarations formerly in `Connes.HalfStack.Dimension` that no main theorem uses. -/

/-! The trace alone gives only m/d ≥ 1/2−9γ. Testing a fixed
polar cutoff first gives m/d ≥ 1−21γ, which suffices for the
normalization in the aggregate estimate. -/

namespace MIPStar.Connes.HalfStack

open AltPort Matrix Finset
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n m j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e ε b Y : ℝ}
variable {c : Channel U β} {s : Aperture.Seed c n γ ν}
variable [NeZero d] (r : Stage s j a e)

theorem lower (hg : 0 < γ) (hc : 21*γ ≤ 1/2) (hj : j ≤ 7)
    (C : Stack.Column U r.P m) : (d:ℝ) ≤ 2*m := by
  have ht := threshold_coverage C.T (show (0:ℝ) < 1/4 by norm_num) le_rfl
  rw [C.gram] at ht
  have hl : matrixTraceReal d (1 - (matrixThresholdPolar C.T (1/4))ᴴ *
      matrixThresholdPolar C.T (1/4)) ≤ 1/2 := by
    linarith only [ht,covered r hg hj,hc,hg]
  have hd := Stack.dimension_lower
    (matrixThresholdPolar_partialIsometry C.T (show (0:ℝ) < 1/4 by norm_num)) hl
  linarith only [hd]

end MIPStar.Connes.HalfStack
