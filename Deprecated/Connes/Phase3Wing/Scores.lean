import Connes.Phase3Wing.Scores
import Deprecated.Connes.Phase3Wing.Routed

/-! Declarations formerly in `Connes.Phase3Wing.Scores` that no main theorem uses. -/

/-! New bounds on the original 49 × 61 rectangle and its 13 × 16
single-square routing. State both results at an arbitrary radius. -/
namespace MIPStar.Connes.Phase3Wing
open Square Crown BlockWing.Span Tradeoff.SingleWing
variable {r a : ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

theorem route : Route scheme find 2 52 :=
  Route.extend (Route.extend (initial good) good stage0) good stage1

theorem obstruction (h : ¬ Witness (tiny r)) : Refutes scheme (r+145) :=
  forbids route all_done finish supplied permits BlockWing.Span.enough Twine.Pins.usable twine h

theorem routed_from (v : Refutes scheme a) (ha : 5 ≤ a) :
    Tradeoff.SingleRect.Result game 13 16 ((a+9)*2+8) := by
  have old := Tradeoff.SingleWing.closed
  have q := bound (p:=plan) (s:=scheme) (u:=8) (a:=a) ha (by decide) layout v
  exact ⟨old.valid,old.nX,old.nY,old.nA,old.nB,old.weights,old.co,q,
    q.trans_lt (sub_lt_self _ (tiny_pos _))⟩

theorem original_of (h : ¬ Witness (tiny r)) : RectResult smaller (2*r+298) := by
  rw [show 2*r+298 = (r+145)*2+8 by omega]
  exact original_from (obstruction h)

theorem routed_of (h : ¬ Witness (tiny r)) :
    Tradeoff.SingleRect.Result game 13 16 (2*r+316) := by
  rw [show 2*r+316 = (r+145+9)*2+8 by omega]
  exact routed_from (obstruction h) (by omega)

#print axioms route
#print axioms obstruction
#print axioms original_of
#print axioms routed_of
end MIPStar.Connes.Phase3Wing
