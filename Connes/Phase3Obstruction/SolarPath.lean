import Connes.Phase3Obstruction.SolarGain

/-! Adapt TangentReach, RayPath and ZephyrPath to the one-sided lamp price of DawnLamp. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar
open Weighted
noncomputable def rate (k : ℕ) : ℝ := if k=0 then 24/5 else 10

end MIPStar.Connes.Phase3Obstruction.Solar

namespace MIPStar.Connes.Phase3Obstruction.Solar.Step
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
variable {d n k q e u w : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d}
variable {a b c h v t : ℝ}

theorem later (g : Metered B n (↑(level (k+1)*q)*t) a b c Z)
    (ht : 0 ≤ t) (hv : t ≤ v) :
    Real.sqrt (cost B.powers (Weighted.block B n Z)) ≤ 10*(↑(level k*q):ℝ)*v := by
  have f : level (k+1) ≤ 2*level k := by
    rw [level,level,mul_comm 2,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have l : (↑(level (k+1)*q):ℝ) ≤ 2*↑(level k*q) := by
    have t := Nat.mul_le_mul_right q f
    rw [mul_assoc] at t
    exact_mod_cast t
  exact g.base.mid_cost.close.trans (by
    linarith only [mul_le_mul_of_nonneg_right l ht, mul_nonneg (Nat.cast_nonneg (α:=ℝ) (level k*q)) ht,
      mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (level k*q))])

#print axioms later
end MIPStar.Connes.Phase3Obstruction.Solar.Step

namespace MIPStar.Connes.Phase3Obstruction.Solar.Wind
open Prism (energy)
open Solar (rate)
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
variable {d n k q e u w z r : ℕ} [NeZero d] {B : Base d} {X : CMatrix d} {a h t v b : ℝ}

theorem rateAfter {x y z : ℝ} (g : Step.Metered B n (↑(level (k+1)*q)*t) x y z X)
    (ht : 0 ≤ t) (hv : t ≤ v) :
    Real.sqrt (cost B.powers (Weighted.block B n X)) ≤ rate k*(↑(level k*q):ℝ)*v := by
  by_cases hk : k=0
  · subst k
    have pos : 0 ≤ ∑ i : Fin 4, Slots.slotPrice B n (.inr (.inl i)) (Weighted.block B n X) :=
      sum_nonneg fun _ _ => Slots.slotPositive B n _ ((sound_block B n).pos g.base.hp)
    have h : y ≤ (↑(level (0+1)*q):ℝ)*t := le_of_sq_le_sq
      (by linarith only [g.cap,pos,sq_nonneg x,sq_nonneg z]) (by positivity)
    apply g.lamp.trans
    norm_num [Solar.rate,level] at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) q)]
  · rw [Solar.rate,if_neg hk]
    exact Step.later g ht hv

end MIPStar.Connes.Phase3Obstruction.Solar.Wind

namespace MIPStar.Connes.Phase3Obstruction.Solar.Wind
open Prism (energy)
open Paid (Saved)

open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
variable {d n k q e u w z r : ℕ} [NeZero d] {B : Base d} {X : CMatrix d} {a h t v b : ℝ}

open Solar (rate)

end MIPStar.Connes.Phase3Obstruction.Solar.Wind
