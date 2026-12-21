import Connes.Phase3Gap.PointForce
import Deprecated.Connes.Phase3Gap.PointTransport
import Deprecated.Connes.Phase3Gap.NewForce

/-! Declarations formerly in `Connes.Phase3Gap.PointForce` that no main theorem uses. -/

/-! The ordered rows and the unmoved rows have different costs.
Separate that ratio from the loss of the enclosing game. -/
namespace MIPStar.Connes.Phase3Gap.Point
open Square Crown Weft Tradeoff
noncomputable section
variable {n m t l d k z : ℕ} {C : ℝ} {c : Board n m}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

theorem orig (read : Point.Reading c C)
    (h : C ≤ 4*2^z) : Forces ((Six.plain n).board c) z := by
  intro d k r T ε u ht he
  apply read (Six.attempt (Six.source (c:=c) u)) ht
  have p : 0 ≤ ε := u.pos
  refine le_trans (mul_le_mul_of_nonneg_right h (by positivity)) ?_
  rw [show 4*2^(z:ℕ)*(ε/4) = 2^z*ε by ring]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

#print axioms orig
end
end MIPStar.Connes.Phase3Gap.Point
