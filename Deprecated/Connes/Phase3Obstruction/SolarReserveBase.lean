import Deprecated.Connes.Phase3Obstruction.SolarSlots

/-! Adapt BriskReserve, BriskShade and JoinCredit to the one-sided lamp price of DawnLamp. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar.Paid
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

end
end MIPStar.Connes.Phase3Obstruction.Solar.Paid

namespace MIPStar.Connes.Phase3Obstruction.Solar.Paid
open AltPort Crown Weighted Hinge FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {P Q : CMatrix d}
variable {r k e q l j z f w b m : ℕ}

end MIPStar.Connes.Phase3Obstruction.Solar.Paid

namespace MIPStar.Connes.Phase3Obstruction.Solar.Paid

open Credit (levelLess atLevel)
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 830000
set_option maxRecDepth 14000
variable {d n k q : ℕ} [NeZero d] {B : Base d} {X Y : CMatrix d} {a h : ℝ}

end MIPStar.Connes.Phase3Obstruction.Solar.Paid
