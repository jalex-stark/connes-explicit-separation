import Deprecated.Connes.Phase3Gap.PointForce
import Connes.Phase3Wing.Halves

/-! In a single board the four columns reject at most eight cells. -/
namespace MIPStar.Connes.Phase3Gap.Point
open Square Crown Weft Tradeoff
noncomputable section
variable {n m z : ℕ} {C : ℝ} {c : Board n m}

theorem half (read : Point.Reading c C)
    (h : 17*C ≤ 96*2^z) : Forces ((Six.plain n).board c) z := by
  intro d k r T ε u ht he
  apply read (Phase3Wing.Halves.attempt (Six.source (c:=c) u)) ht
  have p := mul_le_mul_of_nonneg_right h u.pos
  refine le_trans (b:=2^z*ε) (by linarith only [p]) ?_
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

#print axioms half
end
end MIPStar.Connes.Phase3Gap.Point
