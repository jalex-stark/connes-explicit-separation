import Connes.Phase3Obstruction.FareTravel
import Deprecated.Connes.Phase3Obstruction.TangentShade

/-! Declarations formerly in `Connes.Phase3Obstruction.FareTravel` that no main theorem uses. -/

/-! Smaller movement from the cyclic comparison. For positive
contractions the order charge controls half the squared displacement. -/
namespace MIPStar.Connes.Phase3Obstruction.Fare
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 780000
set_option maxRecDepth 15000
variable {d n : ℕ} [NeZero d] {B : Base d} {X Z : CMatrix d} {q : ℝ}

section
variable (c : Spur.Metered B n q Z)
include c

theorem pair :
    length B.powers n Z ^ 2 + length B.shears n Z ^ 2 + disp B.r Z ^ 2/2 ≤
      2304 * cost B.G Z + 47000000000*q^2 := by
  have h : act (1 : UnitaryMatrix d) Z = Z := by
    change (1:CMatrix d)*Z*star (1:CMatrix d) = Z
    simp
  have z := c.active.powers c.hp c.hu none
  change cost B.powers (act 1 Z) ≤ 96/100*totalFive B.H (act 1 Z) + 22000*(3*q)^2 at z
  rw [h,total_eq] at z
  linarith only [z,c.lamp.travel,c.root.travel,B.split_cost Z,Fare.shears B Z,cost_pos B.shears Z,
    cost_pos B.H Z,sq_nonneg (disp B.r Z),sq_nonneg q]

theorem movement :
    hsNorm (Z - Weighted.block B n Z) ≤ 48*Real.sqrt (cost B.G Z) + 219000*q := by
  have p := c.pos
  have a := distanceHeat B.powers n Z (mid B n Z)
  apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
  rw [Weighted.block,Module.End.mul_apply]
  linarith only [a,Spur.GainInputs.midpoint (B:=B) (n:=n) (Z:=Z),pair c,sq_nonneg q,cost_pos B.G Z,
    Real.sq_sqrt (cost_pos B.G Z),mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) p]

end

end MIPStar.Connes.Phase3Obstruction.Fare
