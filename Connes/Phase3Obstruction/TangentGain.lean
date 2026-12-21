import Connes.Phase3Obstruction.TangentLength

/-! Apply the bound on the sum of the four lengths before
multiplying by the common reach. -/
namespace MIPStar.Connes.Phase3Obstruction.Tangent
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q a b u R : ℝ}

theorem Metered.cross (c : Metered B n q a b u Z) (hr : length B.powers n (mid B n Z) ≤ R) (i : Fin 4) {V : ℝ}
    (j : disp (B.G (Fin.natAdd 5 i)) (mid B n Z) ≤ V) :
    let Y := Weighted.block B n Z
    disp (B.G (Fin.natAdd 5 i)) Y^2 ≤ (3856*q)^2 + 2*V*R +
      2*R*length B.powers n (act (out B i) Y) := by
  have v := c.base.toGainInputs.atMid i
  have p := c.base.pos
  have l := c.left
  have t := mul_le_mul j hr (length_pos _ _ _) ((disp_pos _ _).trans j)
  have y := mul_le_mul_of_nonneg_right hr
    (length_pos B.powers n (act (out B i) (Weighted.block B n Z)))
  have g := oneSided (B.G (Fin.natAdd 5 i)) (X:=mid B n Z) (n:=n) (U:=B.powers)
  dsimp only
  unfold Hinge.out at y ⊢
  rw [Weighted.block,Module.End.mul_apply] at y ⊢
  linarith only [g,t,y,pow_le_pow_left₀ (disp_pos _ _) v 2]

end MIPStar.Connes.Phase3Obstruction.Tangent
