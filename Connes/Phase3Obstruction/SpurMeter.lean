import Connes.Phase3Obstruction.SpurShear

/-! With order checks at the current point and translated starts,
the fixed-origin and shifted power costs both use the shorter series. -/
namespace MIPStar.Connes.Phase3Obstruction.Spur
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 780000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q : ℝ}

structure GainInputs (B : Base d) (n : ℕ) (q : ℝ) (Z : CMatrix d) : Prop where
  pos : 0 ≤ q
  lamp : Brisk.Lamp.Pace B.powers n (8*q) Z
  root : Shear.Pace B.shears n (24*q) Z
  mid_cost : Brisk.Lamp.Pace B.powers n q (mid B n Z)
  other : B.Other (mid B n Z) (5*(32*(24*q))+2*(8*q))
  tests : Passed (Weighted.block B n Z) (3*q) (propagation B)
  start : Passed Z (8*q) (targetTest B)
  self : IsSelfAdjoint (Weighted.block B n Z)
  init : IsSelfAdjoint Z

namespace GainInputs
variable (c : GainInputs B n q Z)
include c

omit c in
theorem midpoint :
    hsNorm (Z-mid B n Z)^2 ≤ length B.shears n Z ^ 2 + disp B.r Z ^ 2/2 := by
  have b := distanceRotate B.r Z (heat B.shears n Z)
  have t := distanceHeat B.shears n Z Z
  rw [sub_self,hsNorm_zero] at t
  rw [mid,Module.End.mul_apply]
  linarith only [b,t]

theorem atMid (i : Fin 4) : disp (B.G (Fin.natAdd 5 i)) (mid B n Z) ≤ 3856*q := by
  rw [show (3856:ℝ)*q = 5*(32*(24*q))+2*(8*q) by ring]
  fin_cases i
  · exact c.other.1
  · exact c.other.2.1
  · exact c.other.2.2.1
  · exact c.other.2.2.2

theorem atEnd : speed B.H (Weighted.block B n Z) ≤ 178*q := by
  have p := c.pos
  apply (sq_le_sq₀ (speed_pos _ _) (by positivity)).mp
  rw [speed_sq]
  have t : Real.sqrt (cost B.powers (Weighted.block B n Z)) ≤ 27*q := c.mid_cost.close
  linarith only [quadLamps B.sum_pow (Weighted.block B n Z),cost_upper t,sq_nonneg q]

end GainInputs

structure Metered (B : Base d) (n : ℕ) (q : ℝ) (Z : CMatrix d) : Prop extends GainInputs B n q Z where
  active : Orders B (3*q) Z
  future : Orders B (3*q) (Weighted.block B n Z)
  hp : 0 ≤ Z
  hu : Z ≤ 1
  steps : n = 50000
  moves : (∑ i : Fin 4, Aggregate.slotPrice B n (.inr (.inl i)) (Weighted.block B n Z)) ≤ 25/4*q^2

namespace Metered
variable (c : Metered B n q Z)
include c

end Metered

end MIPStar.Connes.Phase3Obstruction.Spur
