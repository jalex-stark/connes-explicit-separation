import Connes.Accel.Source
import Connes.Accel.Cost

/-! Explicit aggregate cost of all weighted tests with ten phases.
The factor 720 is 24² + 12² for the powers and the shears. -/
namespace MIPStar.Connes.Accel.Raw
open AltPort Crown Crown.Grid Weighted

variable {d : ℕ} {B : Base d} {D : CMatrix d} {ε θ : ℝ}

theorem bill_bound (h : Raw B D ε) (n : ℕ) :
    bill B D n ≤ (720*(n:ℝ)+2)*ε^2 := by
  have ht := cost_upper (cost_sup B.shears D h.moveShears)
  have hp := cost_upper (cost_sup B.powers D h.movePowers)
  have hr := pow_le_pow_left₀ (disp_pos _ _) h.r 2
  have hn := Nat.cast_nonneg (α:=ℝ) n
  unfold bill
  linarith only [mul_le_mul_of_nonneg_left ht hn,mul_le_mul_of_nonneg_left hp hn,hr]

end MIPStar.Connes.Accel.Raw
