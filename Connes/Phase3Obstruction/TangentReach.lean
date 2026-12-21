import Connes.Phase3Obstruction.TangentGain

/-! After the first cycle the incoming point is already at the end
of a lamp trajectory. Its lamp energy is controlled separately from
the energy of the whole tuple. -/
namespace MIPStar.Connes.Phase3Obstruction.Tangent
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
variable {d n k q e u w : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d}
variable {a b c h v t : ℝ}

theorem later (g : Metered B n (↑(level (k+1)*q)*t) a b c Z)
    (ht : 0 ≤ t) (hv : t ≤ v) :
    Real.sqrt (cost B.powers (Weighted.block B n Z)) ≤ 54*(↑(level k*q):ℝ)*v := by
  have f : level (k+1) ≤ 2*level k := by
    rw [level,level,mul_comm 2,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have l : (↑(level (k+1)*q):ℝ) ≤ 2*↑(level k*q) := by
    have t := Nat.mul_le_mul_right q f
    rw [mul_assoc] at t
    exact_mod_cast t
  exact g.base.mid_cost.close.trans (by
    linarith only [mul_le_mul_of_nonneg_right l ht,
      mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (level k*q))])

#print axioms later
end MIPStar.Connes.Phase3Obstruction.Tangent
