import Connes.Phase3Obstruction.CreditEntries

/-! A linear functional for charges not yet used. The first charge
at the present point and the last charge at the next point together
pay for one step. The remaining functional is exactly the one for
the shorter path. -/
namespace MIPStar.Connes.Phase3Obstruction.Credit
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 730000
set_option maxRecDepth 12000
noncomputable section
variable {d n k q w : ℕ} {B : Base d} {X Y : CMatrix d} {a h b : ℝ}

variable [NeZero d]

omit [NeZero d] in
theorem levelLess (k : ℕ) : levelFee (k+1) ≤ levelFee k := by
  unfold levelFee
  exact one_div_le_one_div_of_le (pow_pos (levelPos k) _)
    (pow_le_pow_left₀ (levelPos k).le (Nat.cast_le.mpr (levelMono (Nat.le_succ _))) _)

omit [NeZero d] in
theorem atLevel {z r : ℝ} (h : levelFee k * z ≤ r^2) : z ≤ (level k*r)^2 := by
  unfold levelFee at h
  rw [one_div,inv_mul_eq_div] at h
  rw [mul_pow,mul_comm]
  exact (div_le_iff₀ (pow_pos (levelPos k) 2)).mp h

end
end MIPStar.Connes.Phase3Obstruction.Credit
