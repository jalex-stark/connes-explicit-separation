import Connes.Move.Pad

/-! Renormalizing (20) after the common enlargement, FINITE2.md §7. -/
namespace MIPStar.Connes.Move

open Matrix AltPort
noncomputable section

variable {d h m n : ℕ} [NeZero d]

theorem scale_norm (r : ℕ) (X : Matrix (Fin n) (Fin m) ℂ) :
    rectHSNorm r X = Real.sqrt ((d : ℝ) / r) * rectHSNorm d X := by
  rw [← Real.sqrt_sq (rectHSNorm_nonneg r X),renorm_sq (d := d),
    Real.sqrt_mul (by positivity),Real.sqrt_sq (rectHSNorm_nonneg _ _)]

theorem scale_energy (r : ℕ) (U : Fin h → UnitaryMatrix m)
    (V : Fin h → UnitaryMatrix n) (X : Matrix (Fin n) (Fin m) ℂ) :
    matrixIntertwiningEnergy r U V X = ((d : ℝ) / r) * matrixIntertwiningEnergy d U V X := by
  simp only [matrixIntertwiningEnergy, renorm_sq (d := d) r, ← Finset.mul_sum]
  rw [mul_left_comm]

theorem scale_trace (r : ℕ) (X : CMatrix n) :
    matrixTraceReal r X = ((d : ℝ) / r) * matrixTraceReal d X := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [matrixTraceReal,matrixTraceReal,div_mul_div_comm,mul_comm (d : ℝ),
    mul_div_mul_right _ _ hd]

end
end MIPStar.Connes.Move
