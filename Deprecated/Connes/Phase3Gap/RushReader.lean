import Connes.Phase3Gap.RushReader
import Deprecated.Connes.Phase3Gap.Minor
import Deprecated.Connes.Phase3Gap.NewForce

/-! Declarations formerly in `Connes.Phase3Gap.RushReader` that no main theorem uses. -/

/-! Assemble the priced Braid reader. The cyclic proof and the
three-block seed use the larger scale. The chord substitutions and
the matching generators use the smaller scale. -/
namespace MIPStar.Connes.Phase3Gap.RushReader
open Square Crown Crest Braid Tradeoff Weft
noncomputable section
variable {d k r l t : ℕ} {ε η : ℝ} {T Z : Rect d k}
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem braidBase : Forces Single14x8.baseBoard 6 := by
  intro d k r T ε u ht he
  apply first (Six.attempt (Six.source (c:=Frame.table) u)) ht
  have p : 2^19*ε ≤ tiny r :=
    (mul_le_mul_of_nonneg_left he (by norm_num)).trans (tiny_mul (by omega))
  linarith only [p]

#print axioms braidBase
end
end MIPStar.Connes.Phase3Gap.RushReader
