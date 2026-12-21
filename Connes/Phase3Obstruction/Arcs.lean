import Connes.Phase3Obstruction.Signs

/-!
Averaging the shorter arc. The CarryWalk potential changes have
mean zero in the central digit, separately for each power. Thus
there is no cross term between the walk length and the potential.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid FiveSharp Weighted Accel Finset
open Skew (account spread)
set_option maxHeartbeats 520000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {x y : UnitaryMatrix d}

def arc (n : F) : ℝ := (min n.val (19-n.val) : ℕ)

end
end MIPStar.Connes.Phase3Obstruction
