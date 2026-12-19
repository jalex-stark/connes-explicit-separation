import Connes.Phase3Obstruction.LensPolar

/-! Concatenate two words. The extra trace cost pairs the two
off-diagonal corners and is at most half the product of the two
displacement allowances. -/
namespace MIPStar.Connes.Phase3Obstruction.Lens
open AltPort Crown Weighted FiveSharp Matrix ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 960000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {P : CMatrix d} {F : Matrix (Fin d) (Fin P.rank) ℂ}
  {x z : UnitaryMatrix d} {y w : UnitaryMatrix P.rank} {α β k j : ℝ}

local notation "tr" => matrixTraceReal 1
local notation "hs" => rectHSNorm 1

namespace Match

omit [NeZero d] in
theorem inv (a : Match P F x y α k) : Match P F x⁻¹ y⁻¹ α k := by
  refine ⟨a.frame,a.pos,by rw [disp_inv];exact a.edge,a.close.inv,?_⟩
  intro T hT
  have e : cut F x⁻¹ = (cut F x)ᴴ := by
    change Fᴴ * (x.valᴴ * F) = (Fᴴ * (x.val * F))ᴴ
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have ht : ‖Tᴴ‖ ≤ 1 := by rw [←star_eq_conjTranspose,norm_star];exact hT
  rw [e,show (y⁻¹).val = y.valᴴ by rfl,←conjTranspose_sub,
    ←matrixTraceReal_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
    matrixTraceReal_mul_comm]
  exact a.test _ ht

theorem cross (a : Match P F x y α k) (b : Match P F z w β j)
    (T : CMatrix P.rank) (ht : ‖T‖ ≤ 1) :
    |tr (T*((leak P F x⁻¹)ᴴ * leak P F z))| ≤ (α*β/2)*P.rank := by
  rw [matrixTraceReal_mul_comm,Matrix.mul_assoc]
  apply (gram _ _).trans
  apply (mul_le_mul_of_nonneg_left ((rectHSNorm_mul_le_right _ _ T).trans
    (mul_le_of_le_one_right (rectHSNorm_nonneg _ _) ht)) (rectHSNorm_nonneg _ _)).trans
  have ha := a.pos
  have hb := b.pos
  apply le_of_sq_le_sq _ (by positivity)
  have l := a.frame.outside a.inv.edge
  have r := b.frame.outside b.edge
  linarith only [mul_le_mul l r (by positivity) (by positivity)]

theorem mul (a : Match P F x y α k) (b : Match P F z w β j) :
    Match P F (x*z) (y*w) (α+β) (k+j) := by
  refine ⟨a.frame,add_nonneg a.pos b.pos,?_,a.close.mul b.close,?_⟩
  · rw [add_mul]
    exact (disp_mul _ _ _).trans (add_le_add a.edge b.edge)
  · intro T hT
    have h : (y*w).val - cut F (x*z) = (y.val-cut F x)*w.val +
        cut F x*(w.val-cut F z) - (leak P F x⁻¹)ᴴ * leak P F z := by
      rw [a.frame.split,Matrix.sub_mul,Matrix.mul_sub]
      change y.val*w.val - _ = _
      abel
    have c := a.test _ (prod (unit w) hT)
    have d := b.test _ (prod hT (a.frame.norm_le x))
    rw [h,Matrix.mul_sub,Matrix.mul_add,matrixTraceReal_sub,matrixTraceReal_add,
      ← Matrix.mul_assoc T (y.val-cut F x),matrixTraceReal_mul_comm 1 _ w.val,
      ← Matrix.mul_assoc w.val T,← Matrix.mul_assoc T (cut F x)]
    exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add c d)) (a.cross b T hT)).trans_eq (by ring))

theorem ad (a : Match P F x y α k) (b : Match P F z w β j) :
    Match P F (ConnesSeven.ad x z) (ConnesSeven.ad y w) (2*α+β) (2*k+j) := by
  rw [show 2*α+β = α+β+α by ring,show 2*k+j = k+j+k by ring]
  exact (a.mul b).mul a.inv

theorem ck (a : Match P F x y α k) (b : Match P F z w β j) :
    Match P F (ConnesSeven.ck x z) (ConnesSeven.ck y w) (2*(α+β)) (2*(k+j)) := by
  rw [show 2*(α+β) = α+β+(β+α) by ring,show 2*(k+j) = k+j+(j+k) by ring]
  exact (a.mul b).mul (b.mul a).inv

end Match
#print axioms Match.mul
end MIPStar.Connes.Phase3Obstruction.Lens
