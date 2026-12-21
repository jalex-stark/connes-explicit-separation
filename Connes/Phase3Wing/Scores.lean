import Connes.Phase3Wing.Facts
import Connes.Phase3Wing.Block
import Connes.Phase3Gap.Layer
import Connes.Tradeoff.SingleWing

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

theorem original_from (v : Refutes scheme a) :
    RectResult smaller (a*2+8) := by
  have z := small_bound (s:=scheme) (j:=8) v (by rw [rect_mass]; decide)
  obtain ⟨nx,ny,na,nb,w⟩ := rect_sizes
  refine ⟨?_,nx,ny,na,nb,w,rect_one,z,z.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans rect_one)

end MIPStar.Connes.Phase3Wing
