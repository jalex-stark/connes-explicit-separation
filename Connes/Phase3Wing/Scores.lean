import Connes.Phase3Wing.Facts
import Connes.Phase3Wing.Routed

/-! New bounds on the original 49 × 61 rectangle and its 13 × 16
single-square routing. State both results at an arbitrary radius. -/
namespace MIPStar.Connes.Phase3Wing
open Square Crown BlockWing.Span Tradeoff.SingleWing
variable {r a : ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure RectResult (G : CGame) (p : ℕ) : Prop where
  valid : G.IsValid
  nX : G.nX = 49
  nY : G.nY = 61
  nA : G.nA = 4
  nB : G.nB = 2
  weights : G.weights.length = 185
  co : G.coValue = 1
  q : G.qValue ≤ 1 - tiny p
  strict : G.qValue < 1

theorem route : Route scheme find 2 52 :=
  Route.extend (Route.extend (initial good) good stage0) good stage1

theorem obstruction (h : ¬ Witness (tiny r)) : Refutes scheme (r+145) :=
  forbids route all_done finish supplied permits BlockWing.Span.enough Twine.Pins.usable twine h

theorem original_from (v : Refutes scheme a) :
    RectResult smaller (a*2+8) := by
  have z := small_bound (s:=scheme) (j:=8) v (by rw [rect_mass]; decide)
  obtain ⟨nx,ny,na,nb,w⟩ := rect_sizes
  refine ⟨?_,nx,ny,na,nb,w,rect_one,z,z.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans rect_one)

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
