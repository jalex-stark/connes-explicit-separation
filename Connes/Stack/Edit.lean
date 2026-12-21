import Connes.Stack.Energy

/-! FINITE2 §5, equation (17). A repeated tuple has the same normalized
energy. Editing the outer action costs at most half the mean squared edit
in addition to twice the original intertwining energy. -/

namespace MIPStar.Connes.Stack

open AltPort Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m h : ℕ}

theorem repeat_energy [NeZero h] (r : ℕ) (U : Fin h → UnitaryMatrix d)
    (v : Fin h → UnitaryMatrix m) (Y : Matrix (Fin m) (Fin d) ℂ) :
    matrixIntertwiningEnergy r (Fin.append U U) (Fin.append v v) Y =
      matrixIntertwiningEnergy r U v Y := by
  unfold matrixIntertwiningEnergy
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, lazyMarkovWeight, Nat.cast_add]
  have hh : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  rw [← two_mul (h : ℝ)]
  field_simp
  ring

theorem edit_generator (r : ℕ) (u : UnitaryMatrix d) (v w : UnitaryMatrix m)
    {Y : Matrix (Fin m) (Fin d) ℂ} (hY : IsStarProjection (Yᴴ * Y)) :
    rectHSNorm r (w.val * Y - Y * u.val)^2 ≤
      2 * rectHSNorm r (v.val * Y - Y * u.val)^2 + 2 * rectHSNorm r (w.val - v.val)^2 := by
  have he : w.val * Y - Y * u.val =
      (v.val * Y - Y * u.val) + (w.val - v.val) * Y := by
    rw [Matrix.sub_mul]
    abel
  rw [he]
  exact (rectHSNorm_add_sq_le r _ _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (rectHSNorm_mul_sq_le_of_partialIsometry r _ hY) (by norm_num)))

theorem edit_energy [NeZero h] (r : ℕ) (U : Fin h → UnitaryMatrix d)
    (v w : Fin h → UnitaryMatrix m) {Y : Matrix (Fin m) (Fin d) ℂ}
    (hY : IsStarProjection (Yᴴ * Y)) {s : ℝ}
    (hs : (∑ j, rectHSNorm r ((w j).val - (v j).val)^2) ≤ (h : ℝ) * s) :
    matrixIntertwiningEnergy r U w Y ≤ 2 * matrixIntertwiningEnergy r U v Y + s / 2 := by
  have ht := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
    fun j _ => edit_generator r (U j) (v j) (w j) hY) (lazyMarkovWeight_nonneg h)
  refine ht.trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, mul_add,
    mul_left_comm (lazyMarkovWeight h) 2, mul_left_comm (lazyMarkovWeight h) 2]
  have he := mul_le_mul_of_nonneg_left hs (lazyMarkovWeight_nonneg h)
  rw [← mul_assoc, lazyMarkovWeight_mul_card] at he
  exact add_le_add le_rfl (by linarith only [he])

#print axioms repeat_energy
#print axioms edit_energy

end MIPStar.Connes.Stack
