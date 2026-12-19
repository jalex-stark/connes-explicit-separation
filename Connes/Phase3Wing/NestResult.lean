import Connes.Phase3Wing.NestPerfect
import Connes.Phase3Wing.NestSound
import Connes.Phase3Wing.Deferred

/-! The nested separation at arbitrary obstruction radius. -/
namespace MIPStar.Connes.Phase3Wing.Nest
open Square Crown BlockWing.Span
variable {a r : ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

structure Result (g : CGame) (p : ℕ) : Prop where
  valid : g.IsValid
  nX : g.nX = 4
  nY : g.nY = 4
  nA : g.nA = 55
  nB : g.nB = 32
  weights : g.weights.length = 16
  co : g.coValue = 1
  finite : g.qValue ≤ 1 - tiny p
  strict : g.qValue < 1

theorem close (ha : 6 ≤ a) (fb : Refutes scheme a) : Result game ((a+19)*2+4) := by
  have q := bound ha fb
  refine ⟨?_,rfl,rfl,rfl,rfl,weights,co,q,q.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans co)

theorem at_threshold (h : ¬ Witness (tiny r)) : Result game (2*r+204) := by
  rw [show 2*r+204 = (r+81+19)*2+4 by omega]
  exact close (by omega) (Deferred.obstruction h)

#print axioms close
#print axioms at_threshold
end MIPStar.Connes.Phase3Wing.Nest
