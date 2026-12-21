import Connes.Weighted.Advance
import Connes.Weighted.Project
import Connes.Weighted.Repeat

/-! The normalization loss in the variable-exponent corner. -/
namespace MIPStar.Connes.Weighted
open AltPort Crown FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d n m g : ℕ} {P Q : CMatrix d} {B : Base d}

theorem six_budget {a b : ℝ} (hb : 0 ≤ b) (h : 6*a ≤ 8*b) (m : ℕ) :
    6 * budget (m+9) a ≤ budget (m+6) b := by
  have hp := mul_le_mul_of_nonneg_left h (tiny_pos (m+9)).le
  rw [budget, mul_left_comm 6]
  apply hp.trans
  rw [← mul_assoc, mul_comm (tiny _), show (8:ℝ) = 2^3 by norm_num]
  exact mul_le_mul_of_nonneg_right (tiny_mul (by omega)) hb

theorem move_lipschitz (x : UnitaryMatrix d) (P Q : CMatrix d) :
    disp x Q ≤ disp x P + 2*hsNorm (P-Q) := by
  have h := triangle (act x Q) (act x P) Q
  rw [← map_sub,act_norm, hsNorm_sub_comm Q P] at h
  unfold disp
  linarith only [h,triangle (act x P) P Q]

end MIPStar.Connes.Weighted
