import Connes.Phase3Gap.SpokeReader
import Deprecated.Connes.Phase3Gap.RushReader

/-! Declarations formerly in `Connes.Phase3Gap.SpokeReader` that no main theorem uses. -/

/-! The two large calculations use the original signed and unsigned
evaluations. Carry the final inequalities, then close the cube relation.
After restoring the two and three sheets the norm is exactly √(3/2). -/
namespace MIPStar.Connes.Phase3Gap.SpokeReader
open Square Crown Crest Tradeoff Weft BlockBias AltPort
noncomputable section
variable {d k r l t : ℕ} {ε η : ℝ} {T Z : Rect d k}
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

theorem saberBase : Forces Single13x8.baseBoard 10 := by
  intro d k r T ε u ht he
  apply first (Six.attempt (Six.source (c:=Saber.table) u)) ht
  have p : 2^23*ε ≤ tiny r :=
    (mul_le_mul_of_nonneg_left he (by norm_num)).trans (tiny_mul (by omega))
  linarith only [p]

#print axioms saberBase
end
end MIPStar.Connes.Phase3Gap.SpokeReader
