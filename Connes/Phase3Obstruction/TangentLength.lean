import Connes.Phase3Obstruction.TangentInput

/-! Add the four translated lengths using a shared bound on the sum
of the squared charges. The shear part of the same budget controls
the four initial displacements. -/
namespace MIPStar.Connes.Phase3Obstruction.Tangent
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1080000
set_option maxRecDepth 15000
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q a b u : ℝ}

namespace Metered
variable (c : Metered B n q a b u Z)
include c

theorem atMid (i : Fin 4) : disp (B.G (Fin.natAdd 5 i)) (mid B n Z) ≤ 2176*a+16*q := by
  rw [show 2176*a+16*q = 17/6*(32*(24*a))+2*(8*q) by ring]
  fin_cases i
  · exact c.other.1.1
  · exact c.other.1.2.1
  · exact c.other.1.2.2.1
  · exact c.other.1.2.2.2

theorem atEnd : speed B.H (Weighted.block B n Z) ≤ 76*b := by
  have p := c.base.pos
  have pb := c.right
  have pu := c.extra
  apply (sq_le_sq₀ (speed_pos _ _) (by positivity)).mp
  rw [speed_sq]
  have t : Real.sqrt (cost B.powers (Weighted.block B n Z)) ≤ 23/2*b := c.lamp
  linarith only [quadLamps B.sum_pow (Weighted.block B n Z),cost_upper t,sq_nonneg b]

end Metered
end MIPStar.Connes.Phase3Obstruction.Tangent
