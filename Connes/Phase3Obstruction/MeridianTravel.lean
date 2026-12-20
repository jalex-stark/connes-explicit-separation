import Connes.Phase3Obstruction.MeridianTrio

/-! Apply the joint shear estimate in SolarTravel. -/
namespace MIPStar.Connes.Phase3Obstruction.Meridian.Energy
open Solar
open Prism (energy pos)
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 780000
set_option maxRecDepth 15000
variable {d n : ℕ} [NeZero d] {B : Base d} {X Z : CMatrix d} {q : ℝ}

section
variable (c : Day.Metered B n q Z)
variable (h₀ : Paid.first B n Z ≤ q^2)
include c h₀

theorem pair :
    length B.powers n Z ^ 2 + length B.shears n Z ^ 2 + disp B.r Z ^ 2/2 ≤
      1156 * energy B Z + 2173000000*q^2 := by
  have h : act (1 : UnitaryMatrix d) Z = Z := by
    change (1:CMatrix d)*Z*star (1:CMatrix d) = Z
    simp
  have z := c.active.powers c.hp c.hu none
  change cost B.powers (act 1 Z) ≤ 96/100*totalFive B.H (act 1 Z) + 22000*(3*q)^2 at z
  rw [h,total_eq] at z
  unfold energy
  linarith only [z,c.lamp.travel,c.root.travel,B.split_cost Z,Meridian.shears c.hp c.hu h₀,cost_pos B.shears Z,
    cost_pos B.H Z,sq_nonneg (disp B.r Z),sq_nonneg (disp B.t Z),sq_nonneg (disp B.u Z),sq_nonneg (disp B.v Z),sq_nonneg q]

theorem movement :
    hsNorm (Z - Weighted.block B n Z) ≤ 34*Real.sqrt (energy B Z) + 46700*q := by
  have p := c.pos
  have a := distanceHeat B.powers n Z (mid B n Z)
  apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
  rw [Weighted.block,Module.End.mul_apply]
  linarith only [a,Day.GainInputs.midpoint (B:=B) (n:=n) (Z:=Z),pair c h₀,sq_nonneg q,pos B Z,
    Real.sq_sqrt (pos B Z),mul_nonneg (Real.sqrt_nonneg (energy B Z)) p]

end
#print axioms movement
end MIPStar.Connes.Phase3Obstruction.Meridian.Energy
