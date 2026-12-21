import Connes.CrownCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import GaoYuZhi.Interface
import Mathlib.Tactic.Abel

/-! SQUARES §4, telescoping signed words along an arbitrary rectangular map.
The group identity below handles inverses without any self-adjointness assumption. -/

namespace MIPStar.Connes.Cut

open Crown AltPort Matrix

noncomputable section
variable {d n : ℕ}

/-- Unnormalized rectangular intertwining inequality. -/
def Cross (F : Matrix (Fin d) (Fin n) ℂ) (x : UnitaryMatrix d) (y : UnitaryMatrix n)
    (a : ℝ) : Prop := rectHSNorm 1 (x.val * F - F * y.val) ≤ a

namespace Cross

variable {F : Matrix (Fin d) (Fin n) ℂ} {x x' : UnitaryMatrix d}
  {y y' : UnitaryMatrix n} {a b : ℝ}

theorem one (F : Matrix (Fin d) (Fin n) ℂ) : Cross F 1 1 0 := by
  change rectHSNorm 1 ((1 : CMatrix d) * F - F * (1 : CMatrix n)) ≤ 0
  simp

theorem mul (h : Cross F x y a) (h' : Cross F x' y' b) :
    Cross F (x*x') (y*y') (a+b) := by
  have he : (x.val*x'.val) * F - F * (y.val*y'.val) =
      (x.val * F - F * y.val) * y'.val + x.val * (x'.val * F - F * y'.val) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  change rectHSNorm 1 (x.val * x'.val * F - F * (y.val * y'.val)) ≤ _
  rw [he]
  refine (rectHSNorm_add_le _ _ _).trans ?_
  rw [rectHSNorm_mul_unitary, rectHSNorm_unitary_mul]
  exact add_le_add h h'

/-- Both names are inverted together. Their intertwining error is unchanged. -/
theorem inv (h : Cross F x y a) : Cross F x⁻¹ y⁻¹ a := by
  have hx : (x⁻¹).val * x.val = 1 := x.prop.1
  have hy : y.val * (y⁻¹).val = 1 := y.prop.2
  have he : (x⁻¹).val * F - F * (y⁻¹).val =
      (x⁻¹).val * (F * y.val - x.val * F) * (y⁻¹).val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc (x⁻¹).val x.val, hx, Matrix.one_mul,
      Matrix.mul_assoc (x⁻¹).val, Matrix.mul_assoc F, hy, Matrix.mul_one]
  unfold Cross
  rw [he, rectHSNorm_two_unitaries, rectHSNorm_sub_comm]
  exact h

end Cross

variable {F : Matrix (Fin d) (Fin n) ℂ} {u : Fin 27 → UnitaryMatrix d}
  {v : Fin 27 → UnitaryMatrix n} {g : Fin 27 → ℝ}

/-- All 41 residuals are evaluated with identical signs in the two dimensions. -/
def residual (x : Fin 27 → UnitaryMatrix d) (i : Fin 41) : CMatrix d :=
  (Crown.read x (words i)).val - (Crown.target (-1 : UnitaryMatrix d) i).val

end
end MIPStar.Connes.Cut
