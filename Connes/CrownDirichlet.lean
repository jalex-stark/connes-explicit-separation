import Connes.CrownHeat

/-! Relative smoothing, sharpening FINITE2 §2. The error in pairing a
heat defect against a second test is a product of displacements. -/
namespace MIPStar.Connes.Crown

open AltPort
noncomputable section
variable {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)

/-- The real bilinear Dirichlet form of one lazy step. -/
def movement : Form (CMatrix d) where
  dot X Y := (metric d).dot (X - matrixLazyMarkov U X) Y
  flip X Y := by
    have a : (metric d).dot (matrixLazyMarkov U X) Y =
        (metric d).dot X (matrixLazyMarkov U Y) := by
      rw [metric_complex,metric_complex,matrixLazyMarkov_pairing]
    rw [(metric d).sub,(metric d).sub,a,(metric d).flip Y,
      (metric d).flip (matrixLazyMarkov U Y)]
  add X Y Z := by
    rw [map_add,add_sub_add_comm,(metric d).add]
  scale a X Y := by
    rw [← Complex.coe_smul,map_smul,← smul_sub,Complex.coe_smul,(metric d).scale]
  pos X := by rw [(metric d).flip,cost_dot]; exact cost_pos _ _

theorem movement_self (X : CMatrix d) : (movement U).dot X X = cost U X := by
  change (metric d).dot (X - matrixLazyMarkov U X) X = _
  rw [(metric d).flip,cost_dot]

end
end MIPStar.Connes.Crown
