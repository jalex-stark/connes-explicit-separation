import Connes.Phase3Obstruction.SolarBlend

/-! Use the sum of the order charges directly on the average.
The four-by-five entries appear once in the local checks. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar
open AltPort Crown ConnesSeven Weighted Heat Hinge Finset Accel
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n : ℕ} [NeZero d] {B : Base d} {X : CMatrix d} {q : ℝ}
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

theorem orderTotal (hp : 0 ≤ X) (hu : X ≤ 1) (h : Credit.localChecks B n X ≤ q^2) :
    2*(∑ i, disp ((B.H i)^19) (blend B X)^2) ≤ q^2 := by
  obtain ⟨p,u⟩ := cone B hp hu
  have z := sum_le_sum (s:=univ) fun i _ => Positive.drift ((B.H i)^19) p u
  rw [←mul_sum] at z
  have y (i : Fin 5) :
      4*price ((B.H i)^19) 1 (blend B X) = ∑ j, spot B (some j) i X := by
    rw [linear]
    exact sum_congr rfl fun j _ => (spotApply B (some j) i X).symm
  rw [Credit.checksEq,Fintype.sum_option] at h
  have g : 0 ≤ ∑ i, spot B none i X := sum_nonneg fun i _ => spotPos B hp _ _
  refine (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num,mul_sum]
  simp only [y]
  rw [sum_comm]
  exact (le_add_of_nonneg_left g).trans ((le_add_of_nonneg_left
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (Aggregate.slotPositive B n (.inr (.inr 0)) hp))).trans h)

theorem orderCost (hp : 0 ≤ X) (hu : X ≤ 1) (h : Credit.localChecks B n X ≤ q^2) :
    16*cost B.powers (blend B X) ≤ 96/100*(4*speed B.H (blend B X))^2+8500*q^2 := by
  let Y := blend B X
  have t := sum_le_sum (s:=univ) fun i _ => tightOrbit (B.H i) Y
  rw [← B.sum_pow (fun z => disp z Y ^ 2),sum_add_distrib,← mul_sum,←mul_sum,cost_sum,
    Nat.cast_ofNat] at t
  rw [mul_pow,speed_sq,totalFive]
  unfold Y at t
  linarith only [t,orderTotal hp hu h,sq_nonneg q,
    show 0 ≤ ∑ i, disp (B.H i) (blend B X) ^ 2 from sum_nonneg fun _ _ => sq_nonneg _]

#print axioms orderCost
end MIPStar.Connes.Phase3Obstruction.Solar
