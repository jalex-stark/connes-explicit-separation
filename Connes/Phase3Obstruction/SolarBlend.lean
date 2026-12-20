import Connes.Phase3Obstruction.SolarAveraged

/-! The average used for the signed pairing preserves the interval
from zero to one. Every linear price on the average is charged by
the four translates already present in the reserve. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar
open AltPort Crown ConnesSeven Weighted Heat Hinge Finset Accel
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d : ℕ} {B : Base d} {X : CMatrix d}
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

theorem blend_eq (B : Base d) (X : CMatrix d) :
    blend B X = (1/4:ℝ) • ((act B.r⁻¹ X + act B.t⁻¹ X) + (act B.u⁻¹ X + act B.v⁻¹ X)) := rfl

theorem cone (B : Base d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    0 ≤ blend B X ∧ blend B X ≤ 1 := by
  rw [blend_eq]
  have a (y : UnitaryMatrix d) := (sound_act y).pos hp
  have b (y : UnitaryMatrix d) := (sound_act y).le_one hu
  constructor
  · exact smul_nonneg (by norm_num) (add_nonneg (add_nonneg (a _) (a _)) (add_nonneg (a _) (a _)))
  apply (smul_le_smul_of_nonneg_left
    (add_le_add (add_le_add (b _) (b _)) (add_le_add (b _) (b _)))
    (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq
  rw [smul_add,smul_add,← add_smul,← add_smul]
  norm_num

theorem linear (B : Base d) (X : CMatrix d) (J : Charge d) :
    4*J (blend B X) = ∑ i : Fin 4, J (act (out B i) X) := by
  have m (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]; rfl
  rw [m,blend_eq,map_smul,smul_eq_mul,map_add,map_add,map_add,add_assoc]
  rw [← mul_assoc,show (4:ℝ)*(1/4) = 1 by norm_num,one_mul]
  rfl

#print axioms cone
#print axioms linear
end MIPStar.Connes.Phase3Obstruction.Solar
