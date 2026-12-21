import Connes.CommonCut.Geometry
import Deprecated.Connes.CommonCut.Route

/-! Declarations formerly in `Connes.CommonCut.Geometry` that no main theorem uses. -/

/-! The estimates of Resolve.Geometry for the zero initial state.
Only the selected projections enter the energy calculation. -/

namespace MIPStar.Connes.CommonCut

namespace Route

open AltPort
open Wide (outside outside_proj)
open Wide (lam endpoint)
open Cover (state)
open Refine (Channel)
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {γ β ν η ρ : ℝ} {sch : Schedule γ β ν η ρ}
variable (a : Route sch U n)

theorem D_le (i : Fin n) : a.D i ≤ 1 :=
  (Finset.single_le_sum (f := a.D) (fun j _ => a.positive j) (Finset.mem_univ i)).trans a.D_sum

variable [NeZero d]

end Route
end MIPStar.Connes.CommonCut
