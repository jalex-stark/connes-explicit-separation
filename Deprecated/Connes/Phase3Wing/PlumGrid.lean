import Deprecated.Connes.Phase3Wing.Plum
import Deprecated.Connes.Phase3Wing.PlumGridPerfect
import Deprecated.Connes.Phase3Wing.PlumGridBound

/-! A four-question separation with 54 and 31 answers. -/
namespace MIPStar.Connes.Phase3Wing.PlumGrid
open Crown
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

structure Result (g : CGame) (p : ℕ) : Prop where
  valid : g.IsValid
  nX : g.nX = 4
  nY : g.nY = 4
  nA : g.nA = 54
  nB : g.nB = 31
  weights : g.weights.length = 16
  co : g.coValue = 1
  finite : g.qValue ≤ 1 - tiny p
  strict : g.qValue < 1

theorem point_of {r : ℕ} (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Result game (2*r+120) := by
  have q := PlumGrid.bound (by omega) (Plum.obstruction h)
  rw [show (r+42+16)*2+4 = 2*r+120 by omega] at q
  refine ⟨?_,rfl,rfl,rfl,rfl,weights,co,q,q.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans co)

end MIPStar.Connes.Phase3Wing.PlumGrid
