import Connes.Phase3Wing.HeddleRect
import Connes.Phase3Wing.VeinBound

/-! Apply the exact folded-bit price to the single rectangular game. -/
namespace MIPStar.Connes.Phase3Wing.Heddle
open Crown BlockWing.Span Tradeoff.SingleWing
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem routed_of {r : ℕ} (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Tradeoff.SingleRect.Result game 13 16 (2*r+105) := by
  have u : Rectangular.Reads scheme (12871040000000/3) := by
    intro d k i T X Q δ ev n ht price
    exact Vein.witness ev n ht price
  exact Rectangular.close (p:=plan) (s:=scheme) (b:=105) closed layout u
    (by norm_num) (by norm_num) h

#print axioms routed_of
end MIPStar.Connes.Phase3Wing.Heddle
