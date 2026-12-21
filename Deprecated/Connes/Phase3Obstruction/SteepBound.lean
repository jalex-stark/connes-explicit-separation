import Connes.Phase3Obstruction.SteepBound
import Deprecated.Connes.Phase3Obstruction.SteepGap

/-! Declarations formerly in `Connes.Phase3Obstruction.SteepBound` that no main theorem uses. -/

/-! ThermalDistance and HeatPath with the improved relative constant.
The shorter time is used for the lamp-only pairing. -/
namespace MIPStar.Connes.Phase3Obstruction.Steep
open AltPort Crown Heat Thermal
set_option maxHeartbeats 790000
set_option maxRecDepth 12000
variable {d h n s : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d} {q : ℝ}
local notation "M" => matrixLazyMarkov U

theorem shortSquared (hn : n = 2^14) (g : Bound U q) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) :
    length U n X ^ 2 ≤ 44 * cost U X + 688128*q^2 := by
  have a := capAt (m:=8192) g X hx (hn.trans (by decide))
  rw [Nat.cast_ofNat] at a
  linarith only [a]

#print axioms shortSquared
end MIPStar.Connes.Phase3Obstruction.Steep
