import Connes.CrownEdit

/-! FINITE2 §8. Apply the finite two-algebra inequality of NORMALIZATION (8)
to recover the missing orientation of the shear. -/
namespace MIPStar.Connes.Crown

open AltPort ConnesRound ConnesALT Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {A D : StarSubalgebra ℂ (CMatrix d)} {B : Base d}
  {V : Fin 9 → UnitaryMatrix d} {δ : ℝ}

theorem act_inv (x : UnitaryMatrix d) (X : CMatrix d) :
    act x⁻¹ X = x.valᴴ * X * x.val := by
  simp only [act, matrixUnitaryConjugation_apply, UnitaryGroup.inv_val, star_star]
  rfl

end
end MIPStar.Connes.Crown
