import Connes.Phase3Obstruction.CometLength

/-!
Each shear can have one large displacement, on a different lamp.
Keep the exceptional coordinate, and retain the original powers on
all the others. Use the commutator control of CenterMotion.
-/
namespace MIPStar.Connes.Phase3Obstruction.Comet
open AltPort Crown Crown.Grid Weighted Heat ConnesSeven Finset
open Variance (Bridges Motion)
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {d : ℕ} {B : Six d} {X Z : CMatrix d} {δ q : ℝ}

theorem fixed (g : Moves B δ) (i : Fin 5) (hi : i ≠ 3) :
    Near δ (ad B.t (B.H i)) (B.H i) := by
  apply Near.ad_self.mpr
  apply Near.ck_one.mp
  fin_cases i
  · exact g.ta
  · exact g.tb
  · exact g.tc
  · exact (hi rfl).elim
  · exact g.te

variable [NeZero d]

end MIPStar.Connes.Phase3Obstruction.Comet
