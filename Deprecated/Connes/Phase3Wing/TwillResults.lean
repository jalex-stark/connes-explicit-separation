import Deprecated.Connes.Phase3Wing.TwillResultsBase
import Deprecated.Connes.Phase3Wing.TwillRouted
import Deprecated.Connes.Phase3Wing.VeinBound
import Deprecated.Connes.Phase3Wing.TwillMix

/-! Declarations formerly in `Connes.Phase3Wing.TwillResults` that no main theorem uses. -/

/-! The three rectangular bounds with individual prices for the first
square and central paths for the second square. -/
namespace MIPStar.Connes.Phase3Wing.Twill
open Crown BlockWing.Span Tradeoff.SingleWing
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768
variable {a r : ℕ}

theorem routed_from (v : Refutes scheme a) (ha : 5 ≤ a) :
    Tradeoff.SingleRect.Result game 13 16 ((a+7)*2+8) := by
  have old := Tradeoff.SingleWing.closed
  have q := Route.bound (p:=plan) (s:=scheme) (u:=8) (a:=a) ha (by decide) layout v
  exact ⟨old.valid,old.nX,old.nY,old.nA,old.nB,old.weights,old.co,q,
    q.trans_lt (sub_lt_self _ (tiny_pos _))⟩

theorem routed_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Tradeoff.SingleRect.Result game 13 16 (2*r+106) := by
  rw [show 2*r+106 = (r+42+7)*2+8 by omega]
  exact routed_from (Vein.obstruction h) (by omega)

end MIPStar.Connes.Phase3Wing.Twill
