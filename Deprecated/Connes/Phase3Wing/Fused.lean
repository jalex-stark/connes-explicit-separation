import Deprecated.Connes.Phase3Wing.Second
import Deprecated.Connes.Phase3Wing.Scores

/-! Use the local direction bridge to certify both groups of mirrors
in parallel. The common amplitude overhead drops from 52 to 30 bits. -/
namespace MIPStar.Connes.Phase3Wing.Fused
open Square Crown BlockWing.Span Tradeoff.SingleWing
variable {r : ℕ}

theorem route : Route scheme find 2 30 := parallel good stage0 second (by decide)

theorem obstruction (h : ¬ Witness (tiny r)) : Refutes scheme (r+123) :=
  forbids route all_done finish supplied permits BlockWing.Span.enough Twine.Pins.usable twine h

theorem original_of (h : ¬ Witness (tiny r)) : RectResult smaller (2*r+254) := by
  rw [show 2*r+254 = (r+123)*2+8 by omega]
  exact original_from (obstruction h)

theorem routed_of (h : ¬ Witness (tiny r)) :
    Tradeoff.SingleRect.Result game 13 16 (2*r+272) := by
  rw [show 2*r+272 = (r+123+9)*2+8 by omega]
  exact routed_from (obstruction h) (by omega)

#print axioms route
#print axioms obstruction
#print axioms original_of
#print axioms routed_of
end MIPStar.Connes.Phase3Wing.Fused
