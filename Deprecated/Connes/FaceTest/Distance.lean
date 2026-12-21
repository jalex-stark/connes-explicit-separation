import Connes.FaceTest.Distance
import Deprecated.Connes.Permit.Allowance
import Deprecated.Connes.RootCover.Variance

/-! Declarations formerly in `Connes.FaceTest.Distance` that no main theorem uses. -/

/-! A geometric lower bound for the distance from a low-rank test
to a transported positive image, up to its smoothed energy. -/
namespace MIPStar.Connes.FaceTest

open AltPort Gauge

open Survey (outside outside_proj)

open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}

variable {p X Y Z : CMatrix d}

theorem balance {e x : ℝ} (he : 0 ≤ e) (hx : 0 ≤ x) :
    2^28 * Real.sqrt (e * x) ≤ 2^60 * e + x/64 := by
  rw [Real.sqrt_mul he]
  have hh := sq_nonneg (2^30 * Real.sqrt e - Real.sqrt x / 8)
  rw [sub_sq,mul_pow,div_pow,Real.sq_sqrt he,Real.sq_sqrt hx] at hh
  linarith only [hh]

end MIPStar.Connes.FaceTest
