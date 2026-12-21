import Deprecated.Connes.Phase3Wing.Priced
import Deprecated.Connes.Phase3Wing.Finish
import Deprecated.Connes.Phase3Wing.Shortcut

/-! Defer the expensive mirrors until all the necessary angles are
known. At that point the trit synthesis fits in the same budget as
an ordinary registered product. -/
namespace MIPStar.Connes.Phase3Wing.Deferred
open Square Crown BlockWing.Span Tradeoff.SingleWing
variable {r : ℕ}
set_option maxHeartbeats 2200000

theorem obstruction (h : ¬ Witness (tiny r)) : Refutes scheme (r+81) := by
  intro d k T X Q ht ev
  have n := (tiny_pos (r+81)).le
  obtain ⟨g,u⟩ := registers Fused.route all_done ev n
  have a := Phase3Wing.finish g u (full g ev n)
  apply h (Phase3Wing.cut u a (by linarith only [g.nonneg]) directs permits
    BlockWing.Span.enough Twine.Pins.usable Priced.reader ht ?_)
  have q : 2^57*tiny (r+81) ≤ tiny (r+24) := tiny_mul (by omega)
  linarith only [q,n]

theorem original_of (h : ¬ Witness (tiny r)) : RectResult smaller (2*r+170) := by
  rw [show 2*r+170 = (r+81)*2+8 by omega]
  exact original_from (obstruction h)

theorem routed_of (h : ¬ Witness (tiny r)) :
    Tradeoff.SingleRect.Result game 13 16 (2*r+188) := by
  rw [show 2*r+188 = (r+81+9)*2+8 by omega]
  exact routed_from (obstruction h) (by omega)

#print axioms obstruction
#print axioms original_of
#print axioms routed_of
end MIPStar.Connes.Phase3Wing.Deferred
