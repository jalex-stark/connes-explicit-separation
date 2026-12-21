import Connes.Move.Interface
import GaoYuZhi.Interface

/-! A common dimension enlargement for FINITE2.md §7.
Pad every unitary by the identity on the same spare space. -/
namespace MIPStar.Connes.Move

open Matrix AltPort
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {d h : ℕ}

/-- Changing only the denominator rescales the squared trace norm. -/
theorem renorm_sq {ι κ : Type} [Fintype ι] [Fintype κ] [NeZero d]
    (n : ℕ) (X : Matrix ι κ ℂ) :
    rectHSNorm n X ^ 2 = ((d : ℝ) / n) * rectHSNorm d X ^ 2 := by
  rw [rectHSNorm_sq,rectHSNorm_sq]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [div_mul_div_comm,mul_comm (d : ℝ),mul_div_mul_right _ _ hd]

end
end MIPStar.Connes.Move
