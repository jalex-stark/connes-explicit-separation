import Connes.HalfStack.Stage
import Deprecated.Connes.RootCover.Variance

/-! Declarations formerly in `Connes.HalfStack.Stage` that no main theorem uses. -/

/-! Keep the Ramp pullback while tracking a half-identity target. -/
namespace MIPStar.Connes.HalfStack

open AltPort
open Ramp (growth growth_bound missing twice defect movement)
open Refine (Channel)
open Aperture (Seed)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e : ℝ}
variable {c : Channel U β} {s : Seed c n γ ν}

namespace Stage

variable (r : Stage s j a e)

theorem distance [NeZero d] (hj : j ≤ 7) (hg : 0 < γ) :
    (∑ i, hsNorm (c.F (r.P i)-r.P i)^2) ≤ movement γ β e :=
  (FineCut.map_bounds c r.P (fun i => (r.proj i).nonneg)
    (inv_pos.mpr hg) (r.row hj hg)).2.trans
      (add_le_add (mul_le_mul_of_nonneg_left r.energy (by norm_num)) le_rfl)

end Stage

end MIPStar.Connes.HalfStack
