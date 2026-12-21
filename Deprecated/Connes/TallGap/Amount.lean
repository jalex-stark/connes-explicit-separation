import Connes.TallGap.Amount
import Deprecated.Connes.TallGap.Control

/-! Declarations formerly in `Connes.TallGap.Amount` that no main theorem uses. -/

/-! Bound a whole family of positive half-rank tests on the stack.
The unscaled bound is normalized by d. The last step renormalizes
to m with the actual coverage ratio. -/

namespace MIPStar.Connes.TallGap

open AltPort Matrix Finset
open Radius (lift lift_test lift_hs total transfer)
open Refine (Channel)
open HalfStack (Stage)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d h n m j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e D g b : ℝ}
variable {c : Channel U β} {s : Aperture.Seed c n γ ν}
variable {ι : Type} [Fintype ι] {X : ι → CMatrix m}

private theorem solve {x y z L V A B : ℝ} (h : g*x ≤ y + z)
    (hz : z ≤ 2^44 * B) (hy : y ≤ 2*L + 8*V) (hv : V ≤ A) :
    g/2*x ≤ L + (4*A + 2^43*B) := by
  linarith only [h,hz,hy,hv]

variable (w : Tuned c) (r : Stage s j a e) (C : Stack.Column U r.P m)

end MIPStar.Connes.TallGap
