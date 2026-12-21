import Deprecated.Connes.BinaryScore.InterfaceBase

/-! The squared normalization defect is at most four times the event consistency penalty. -/
namespace MIPStar.Connes.BinaryScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def dprod (u v : H) : ℝ := (inner ℂ u v).re

theorem dprod_swap (u v : H) : dprod u v = dprod v u := by
  unfold dprod
  rw [← inner_conj_symm (𝕜 := ℂ) u v]
  rfl

theorem dprod_self (u : H) : dprod u u = ‖u‖^2 := by
  unfold dprod
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

variable {A : Type} [Fintype A]

end MIPStar.Connes.BinaryScore
