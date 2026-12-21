import Connes.Phase3Obstruction.Quad

/-! Sharpen the minorExceptional shear coefficient from 9 to 8.1.
The argument uses the coordinate charge in HeatOrbit,
and the orbit decomposition in HeatShear. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted Heat Finset ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
variable {d : ℕ} {L : Fin 5 → UnitaryMatrix d} {Y Z : CMatrix d} {δ : ℝ}

theorem minorException (hδ : 0 ≤ δ) (k : Fin 5)
    (s : disp (L k) Z ≤ 8*speed L Y + 2*δ)
    (h : ∀ i, i ≠ k → disp (L i) Z ≤ disp (L i) Y + 2*δ) :
    speed L Z ≤ 81/10*speed L Y + 5*δ := by
  have hp := speed_pos L Y
  have a := charge (L:=L) (Y:=Y) (Z:=Z) (Equiv.refl _) (δ:=2*δ) (by positivity)
    (fun i => if i = k then (8*speed L Y + 2*δ)^2 else 0) (by
      intro i
      dsimp only
      by_cases b : i = k
      · subst i
        rw [if_pos rfl]
        exact (pow_le_pow_left₀ (disp_pos _ _) s 2).trans (le_add_of_nonneg_left (sq_nonneg _))
      rw [if_neg b,add_zero]
      exact pow_le_pow_left₀ (disp_pos _ _) (h i b) 2)
  simp only [sum_ite_eq',mem_univ,if_true] at a
  apply (sq_le_sq₀ (speed_pos _ _) (by positivity)).mp
  linarith only [a,speed_sq L Y,speed_sq L Z,sq_nonneg δ,sq_nonneg (speed L Y),mul_nonneg hp hδ]

variable {d : ℕ} {B : Six d} {X : CMatrix d} {δ : ℝ} (g : Moves B δ)
include g

end MIPStar.Connes.Phase3Obstruction
