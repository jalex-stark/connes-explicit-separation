import Connes.Phase3Obstruction.SolarLamp

/-! Adapt AggregateFleet, AggregateQuotas and BriskEntries to the one-sided lamp price of DawnLamp. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar.Slots
open Dawn (lampCost lampCostPos lampCostGap)
open AltPort Crown Weighted Hinge Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
noncomputable section

variable {d n k i : ℕ} {X Y : CMatrix d} {q v : ℝ}

def factor : Slot → ℝ
  | .inl j => if j = 0 then 1/121 else if j = 1 then 9/16 else 25
  | .inr (.inl _) => 49/16
  | .inr (.inr j) => if j = 0 then 64 else 1

theorem factorPos (j : Slot) : 0 ≤ factor j := by
  rcases j with (j|j|j)
  · fin_cases j <;> norm_num [factor]
  · norm_num [factor]
  · fin_cases j <;> norm_num [factor]

def lanePrice (B : Base d) (j : Fin 3) : Charge d :=
  if j = 0 then shearPrice B else lampCost B

def halfTime (n : ℕ) (t : Fin (n/2)) : Fin (n+1) := ⟨t.val, by omega⟩

def slotPrice (B : Base d) (n : ℕ) : Slot → Charge d
  | .inl j => ∑ t : Fin (n+1), (lanePrice B j).comp ((track B (j,t)).restrictScalars ℝ)
  | .inr (.inl j) => ∑ t : Fin (n/2),
      (lampCost B).comp ((probeAt B n 0 j (halfTime n t)).restrictScalars ℝ)
  | .inr (.inr j) => (1/64:ℝ) • (extras B).comp
      ((track B (0,tipTime n j)).restrictScalars ℝ)

theorem evalFamily (n : ℕ) (J : Charge d) (T : Fin (n+1) → Chan d) (X : CMatrix d) :
    (∑ t, J.comp ((T t).restrictScalars ℝ)) X = ∑ t, J (T t X) := by
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply]

theorem slotLane (B : Base d) (X : CMatrix d) (n : ℕ) (j : Fin 3) :
    slotPrice B n (.inl j) X =
      ∑ t : Fin (n+1), lanePrice B j (track B (j,t) X) := by
  rw [slotPrice]
  exact evalFamily n (lanePrice B j) (fun t => track B (j,t)) X

theorem slotMove (B : Base d) (X : CMatrix d) (n : ℕ) (j : Fin 4) :
    slotPrice B n (.inr (.inl j)) X =
      ∑ t : Fin (n/2), lampCost B (probeAt B n 0 j (halfTime n t) X) := by
  rw [slotPrice]
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply]

theorem slotTip (B : Base d) (X : CMatrix d) (n : ℕ) (j : Fin 2) :
    slotPrice B n (.inr (.inr j)) X = 1/64 * extras B (track B (0,tipTime n j) X) := rfl

variable [NeZero d]

theorem slotPositive (B : Base d) (n : ℕ) (j : Slot) (hp : 0 ≤ X) :
    0 ≤ slotPrice B n j X := by
  rcases j with (j|j|j)
  · rw [slotLane]
    apply sum_nonneg
    intro t _
    have u := (sound_track B (j,t)).pos hp
    unfold lanePrice
    split
    · exact shearPositive B u
    · exact lampCostPos B u
  · rw [slotMove]
    exact sum_nonneg fun t _ => lampCostPos B ((sound_probe _ _ _ _ _).pos hp)
  · rw [slotTip]
    exact mul_nonneg (by norm_num) (extras_pos B ((sound_track _ _).pos hp))

theorem slotChargePos (B : Base d) (n : ℕ) (hp : 0 ≤ X) (j : Slot) :
    0 ≤ factor j * slotPrice B n j X :=
  mul_nonneg (factorPos _) (slotPositive B n j hp)


#print axioms slotChargePos
end
end MIPStar.Connes.Phase3Obstruction.Solar.Slots

namespace MIPStar.Connes.Phase3Obstruction.Solar.Paid
open Credit (localChecks checkPos readChecks)
open Dawn (lampCost lampCostPos lampCostGap)
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 790000
set_option maxRecDepth 12000
noncomputable section
variable {d n : ℕ} {B : Base d} {X : CMatrix d} {q : ℝ}

def first (B : Base d) (n : ℕ) : Charge d :=
  (∑ i : Fin 3, Slots.factor (.inl i) • Slots.slotPrice B n (.inl i)) +
  Slots.slotPrice B n (.inr (.inr 1)) + (1/9:ℝ) • localChecks B n

def last (B : Base d) (n : ℕ) : Charge d :=
  (49/16:ℝ) • (∑ i : Fin 4, Slots.slotPrice B n (.inr (.inl i))) + (1/9:ℝ) • localChecks B n

theorem firstEq (B : Base d) (n : ℕ) (X : CMatrix d) :
    first B n X = (∑ i : Fin 3, Slots.factor (.inl i) * Slots.slotPrice B n (.inl i) X) +
      Slots.slotPrice B n (.inr (.inr 1)) X + 1/9 * localChecks B n X := by
  simp only [first,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem lastEq (B : Base d) (n : ℕ) (X : CMatrix d) :
    last B n X = 49/16*(∑ i : Fin 4, Slots.slotPrice B n (.inr (.inl i)) X) + 1/9 * localChecks B n X := by
  simp only [last,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

variable [NeZero d]

theorem firstPos (B : Base d) (n : ℕ) (hp : 0 ≤ X) : 0 ≤ first B n X := by
  rw [firstEq]
  exact add_nonneg (add_nonneg (sum_nonneg fun _ _ => Slots.slotChargePos B n hp _)
    (Slots.slotPositive B n _ hp)) (mul_nonneg (by norm_num) (checkPos B n hp))

theorem lastPos (B : Base d) (n : ℕ) (hp : 0 ≤ X) : 0 ≤ last B n X := by
  rw [lastEq]
  exact add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Slots.slotPositive B n _ hp))
    (mul_nonneg (by norm_num) (checkPos B n hp))

theorem readFirst (hp : 0 ≤ X) (f : first B n X ≤ q^2) :
    (∀ i : Fin 3, Slots.factor (.inl i) * Slots.slotPrice B n (.inl i) X ≤ q^2) ∧
    Slots.slotPrice B n (.inr (.inr 1)) X ≤ q^2 ∧ localChecks B n X ≤ (3*q)^2 := by
  rw [firstEq] at f
  have l := sum_nonneg (s:=univ) fun i _ => Slots.slotChargePos B n hp (.inl i)
  have r := Slots.slotPositive B n (.inr (.inr 1)) hp
  have h := checkPos B n hp
  refine ⟨fun i => ?_,by linarith only [f,l,h],by linarith only [f,l,r]⟩
  exact (single_le_sum (f:=fun j => Slots.factor (.inl j) * Slots.slotPrice B n (.inl j) X)
    (fun j _ => Slots.slotChargePos B n hp _) (mem_univ i)).trans (by linarith only [f,r,h])

theorem readLast (hp : 0 ≤ X) (f : last B n X ≤ q^2) :
    (∑ i : Fin 4, Slots.slotPrice B n (.inr (.inl i)) X) ≤ 16/49*q^2 ∧ localChecks B n X ≤ (3*q)^2 := by
  rw [lastEq] at f
  have l := sum_nonneg (s:=univ) fun i _ => Slots.slotPositive B n (.inr (.inl i)) hp
  exact ⟨by linarith only [f,checkPos B n hp],by linarith only [f,l]⟩

#print axioms readLast
end
end MIPStar.Connes.Phase3Obstruction.Solar.Paid
