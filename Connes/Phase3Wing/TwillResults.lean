import Connes.Phase3Wing.TwillRouted
import Connes.Phase3Wing.TwillNest
import Connes.Phase3Wing.VeinBound

/-! The three rectangular bounds with individual prices for the first
square and central paths for the second square. -/
namespace MIPStar.Connes.Phase3Wing.Twill
open Crown BlockWing.Span Tradeoff.SingleWing
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768
variable {a r : ℕ}

theorem nested_from (ha : 6 ≤ a) (fb : Refutes scheme a) :
    Nest.Result Nest.game ((a+16)*2+4) := by
  have q := Nested.bound ha fb
  refine ⟨?_,rfl,rfl,rfl,rfl,Nest.weights,Nest.co,q,q.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans Nest.co)

theorem original_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    RectResult smaller (2*r+92) := Vein.original_of h

theorem nested_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Nest.Result Nest.game (2*r+120) := by
  rw [show 2*r+120 = (r+42+16)*2+4 by omega]
  exact nested_from (by omega) (Vein.obstruction h)

#print axioms original_of
#print axioms nested_of
end MIPStar.Connes.Phase3Wing.Twill
