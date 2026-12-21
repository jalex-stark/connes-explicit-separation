import Connes.Accel.Six
import Deprecated.Connes.Accel.Base
import Deprecated.Connes.SixChannel

/-! Declarations formerly in `Connes.Accel.Six` that no main theorem uses. -/

/-! The split tuple after corner extraction. This uses the improved
1/200 gap with squared error 2^51 times the squared unsigned tolerance. -/
namespace MIPStar.Connes.Accel
open AltPort Crown Weighted SixGap
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
variable {d n r : ℕ} [NeZero d] {B : Six d} {δ q : ℝ}

theorem six_active (g : B.Strong δ) (up : r ≤ 3800) (hd : δ ≤ tiny (r+90)) :
    Ready B.H (tiny r) ∧ Ready B.G (tiny r) :=
  six_tight g up (hd.trans (tiny_anti (by omega)))

#print axioms six_active
end MIPStar.Connes.Accel
