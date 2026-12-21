import Connes.Phase3Obstruction.BriskEntries

/-! A linear functional for charges not yet used. The first charge
at the present point and the last charge at the next point together
pay for one step. The remaining functional is exactly the one for
the shorter path. -/
namespace MIPStar.Connes.Phase3Obstruction.Brisk
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 730000
set_option maxRecDepth 12000
noncomputable section
variable {d n k q w : ℕ} {B : Base d} {X Y : CMatrix d} {a h b : ℝ}

def reserve (B : Base d) (n : ℕ) : ℕ → Charge d
  | 0 => first B n
  | k+1 => levelFee (k+1) • first B n +
    (levelFee k • last B n + reserve B n k).comp ((Weighted.block B n).restrictScalars ℝ)

theorem reserveStep (B : Base d) (n k : ℕ) (X : CMatrix d) :
    reserve B n (k+1) X =
      levelFee (k+1)*first B n X +
      levelFee k*last B n (Weighted.block B n X) +
      reserve B n k (Weighted.block B n X) := by
  rw [reserve]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,
    LinearMap.restrictScalars_apply,add_assoc]

structure Saved (B : Base d) (n k q : ℕ) (a h : ℝ) (X : CMatrix d) : Prop where
  pos : 0 ≤ h
  cap : (q*h)^2 + reserve B n k X + k*a^2 ≤ (q*a)^2

variable [NeZero d]

theorem reservePos (B : Base d) (n k : ℕ) (hp : 0 ≤ X) : 0 ≤ reserve B n k X := by
  induction k generalizing X with
  | zero => exact firstPos B n hp
  | succ k ih =>
    rw [reserveStep]
    have hy := (sound_block B n).pos hp
    exact add_nonneg (add_nonneg (mul_nonneg (levelBase _).1 (firstPos B n hp))
      (mul_nonneg (levelBase _).1 (lastPos B n hy))) (ih hy)

theorem Saved.bound (s : Saved B n k q a h X) (hp : 0 ≤ X) (hq : 1 ≤ q)
    (ha : 0 ≤ a) : h ≤ a := by
  have p : 0 < (q:ℝ) := by exact_mod_cast hq
  apply (mul_le_mul_iff_right₀ p).mp
  apply (sq_le_sq₀ (mul_nonneg p.le s.pos) (by positivity)).mp
  linarith only [s.cap,reservePos B n k hp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg a)]

open Credit (levelLess atLevel)

end
end MIPStar.Connes.Phase3Obstruction.Brisk
