import Connes.Phase3Obstruction.SolarReserve

/-! Adapt CreditInputs and JoinSplit to the one-sided lamp price of DawnLamp. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar.Paid
open Dawn (lampCost lampCostPos lampCostGap)
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 630000
set_option maxRecDepth 12000
variable {d n m : ℕ} [NeZero d] {B : Base d} {X Z : CMatrix d} {a q t : ℝ}

omit [NeZero d] in
theorem lanes (u : ∀ i : Fin 3, Slots.factor (.inl i) * Slots.slotPrice B n (.inl i) X ≤ q^2) :
    (∑ t : Fin (n+1), evaluate (shearPrice B) (heat B.shears t.val X)) ≤ (11*q)^2 ∧
    (∑ t : Fin (n+1), evaluate (lampCost B) (heat B.powers t.val X)) ≤ (4/3*q)^2 ∧
    (∑ t : Fin (n+1), evaluate (lampCost B) (heat B.powers t.val (mid B n X))) ≤ (1/5*q)^2 := by
  have t (i : Fin 3) : Slots.factor (.inl i) *
      (∑ j : Fin (n+1), evaluate (Slots.lanePrice B i) (Weighted.track B (i,j) X)) ≤ q^2 := by
    have a := u i
    rw [Slots.slotLane] at a
    exact a
  have m (i : Fin 3) (c : ℝ) (hc : Slots.factor (.inl i) * c^2 = 1)
      (hp : 0 < Slots.factor (.inl i)) :
      (∑ j : Fin (n+1), evaluate (Slots.lanePrice B i) (Weighted.track B (i,j) X)) ≤ (c*q)^2 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_pow,← mul_assoc,hc,one_mul]
    exact t i
  refine ⟨m 0 11 (by norm_num [Slots.factor]) (by norm_num [Slots.factor]),
    m 1 (4/3) (by norm_num [Slots.factor]) (by norm_num [Slots.factor]),?_⟩
  have e : Slots.factor (.inl 2) = 25 := by
    rw [Slots.factor, if_neg (by decide : (2:Fin 3) ≠ 0), if_neg (by decide : (2:Fin 3) ≠ 1)]
  exact m 2 (1/5) (by rw [e]; norm_num) (by rw [e]; norm_num)


end MIPStar.Connes.Phase3Obstruction.Solar.Paid

namespace MIPStar.Connes.Phase3Obstruction.Solar.Paid
open Dawn (lampCost lampCostPos lampCostGap)
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 840000
set_option maxRecDepth 14000
variable {d n m : ℕ} [NeZero d] {B : Base d} {X Z : CMatrix d} {a b q t : ℝ}

theorem split (hp : 0 ≤ Z) (hy : 0 ≤ X)
    (h : Paid.first B n Z + Paid.last B n X + (budget m t)^2 ≤ q^2) :
    ∃ a b u : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ u ∧
      budget (m+1) t ≤ a ∧ budget (m+1) t ≤ b ∧
      (∑ i : Fin (n+1), evaluate (shearPrice B) (heat B.shears i.val Z)) ≤ (11*a)^2 ∧
      (∑ i : Fin (n+1), evaluate (lampCost B) (heat B.powers i.val (mid B n Z))) ≤ (1/5*b)^2 ∧
      Credit.localChecks B n X ≤ (3*u)^2 ∧
      a^2 + b^2 + u^2 + 49/16*(∑ i : Fin 4, Slots.slotPrice B n (.inr (.inl i)) X) ≤ q^2 := by
  let F := fun i : Fin 3 => Slots.factor (.inl i)*Slots.slotPrice B n (.inl i) Z
  let s := budget (m+1) t
  let a := Real.sqrt (F 0+s^2)
  let b := Real.sqrt (F 2+s^2)
  let u := Real.sqrt (Credit.localChecks B n X / 9)
  have z (i : Fin 3) : 0 ≤ F i := Slots.slotChargePos B n hp _
  have e : a^2 = F 0+s^2 := Real.sq_sqrt (add_nonneg (z 0) (sq_nonneg _))
  have f : b^2 = F 2+s^2 := Real.sq_sqrt (add_nonneg (z 2) (sq_nonneg _))
  have g : u^2 = Credit.localChecks B n X / 9 :=
    Real.sq_sqrt (div_nonneg (Credit.checkPos B n hy) (by norm_num))
  refine ⟨a,b,u,Real.sqrt_nonneg _,Real.sqrt_nonneg _,Real.sqrt_nonneg _,
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (z 0)),
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (z 2)),?_,?_,?_,?_⟩
  · have l : F 0 ≤ a^2 := e.ge.trans' (le_add_of_nonneg_right (sq_nonneg _))
    have m (i : Fin 3) (v : ℝ) (h : F i ≤ a^2) (hc : Slots.factor (.inl i) * v^2 = 1)
        (hpos : 0 < Slots.factor (.inl i)) :
        (∑ j : Fin (n+1), evaluate (Slots.lanePrice B i) (Weighted.track B (i,j) Z)) ≤ (v*a)^2 := by
      apply (mul_le_mul_iff_right₀ hpos).mp
      rw [mul_pow,←mul_assoc,hc,one_mul]
      unfold F at h
      rw [Slots.slotLane] at h
      exact h
    exact m 0 11 l (by norm_num [Slots.factor]) (by norm_num [Slots.factor])
  · have l : F 2 ≤ b^2 := f.ge.trans' (le_add_of_nonneg_right (sq_nonneg _))
    change Slots.factor (.inl 2)*Slots.slotPrice B n (.inl 2) Z ≤ _ at l
    rw [Slots.slotLane,show Slots.factor (.inl 2) = 25 by rw [Slots.factor, if_neg (by decide : (2:Fin 3) ≠ 0), if_neg (by decide : (2:Fin 3) ≠ 1)]] at l
    change 25*(∑ i : Fin (n+1), evaluate (lampCost B) (heat B.powers i.val (mid B n Z))) ≤ b^2 at l
    linarith only [l]
  · linarith only [g]
  · have k : budget m t = s + s := (budget_double m t).symm
    rw [k,Paid.firstEq,Paid.lastEq] at h
    have j : (∑ i : Fin 3, F i) = F 0 + (F 1+F 2) := by
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl
    unfold F at j
    rw [j] at h
    have v := z 1
    unfold F at e f v
    linarith only [h,v,e,f,g,sq_nonneg s,Credit.checkPos B n hp,
      Slots.slotPositive B n (.inr (.inr 1)) hp]

#print axioms split
end MIPStar.Connes.Phase3Obstruction.Solar.Paid
