import Deprecated.Connes.Phase3Gap.DrakeGameBase
import Deprecated.Connes.Phase3Wing.TwillBundle
import Deprecated.Connes.Phase3Gap.WovenGame
import Deprecated.Connes.Phase3Gap.Skiff

/-! Declarations formerly in `Connes.Phase3Gap.DrakeGame` that no main theorem uses. -/

/-! After fixing the two row anchors on each moved question, omit
one selector bit on a branch of six columns. To compare the
selectors against the same reference, use the opposite sign on
the three columns belonging to the middle matching. -/
namespace MIPStar.Connes.Phase3Gap.Drake
open Square Crown Tradeoff Bundle Bay
open Tradeoff.Single (Plan)
set_option maxHeartbeats 34000000
set_option maxRecDepth 65536

theorem accepted : Blend.safe DrakeBoard.plan Saber.table rules DrakeBoard.partner := by decide +kernel

theorem base {C : ℝ} {z : ℕ} (h : Point.Reading Saber.table C) (e : 37*C ≤ 16*2^z) :
    Point.Forces original z :=
  Fork.forces DrakeBoard.valid DrakeBoard.ready accepted ok h e

end MIPStar.Connes.Phase3Gap.Drake
