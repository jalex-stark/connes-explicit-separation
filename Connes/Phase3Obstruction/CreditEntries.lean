import Connes.Phase3Obstruction.AggregateRate

/-! Split a unit's charges into those at its initial point and
those at the result. Some endpoint and order charges are paid
twice to retain the simple tests at recuts. -/
namespace MIPStar.Connes.Phase3Obstruction.Credit
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 790000
set_option maxRecDepth 12000
noncomputable section
variable {d n : ℕ} {B : Base d} {X : CMatrix d} {q : ℝ}

def localChecks (B : Base d) (n : ℕ) : Charge d :=
  (64:ℝ) • Aggregate.slotPrice B n (.inr (.inr 0)) + ∑ j, ∑ i, spot B j i

def first (B : Base d) (n : ℕ) : Charge d :=
  (∑ i : Fin 3, Aggregate.factor (.inl i) • Aggregate.slotPrice B n (.inl i)) +
  Aggregate.slotPrice B n (.inr (.inr 1)) + localChecks B n

def last (B : Base d) (n : ℕ) : Charge d :=
  (4/25:ℝ) • (∑ i : Fin 4, Aggregate.slotPrice B n (.inr (.inl i))) + localChecks B n

theorem checksEq (B : Base d) (n : ℕ) (X : CMatrix d) :
    localChecks B n X = 64*Aggregate.slotPrice B n (.inr (.inr 0)) X + ∑ j, ∑ i, spot B j i X := by
  simp only [localChecks,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem firstEq (B : Base d) (n : ℕ) (X : CMatrix d) :
    first B n X = (∑ i : Fin 3, Aggregate.factor (.inl i) * Aggregate.slotPrice B n (.inl i) X) +
      Aggregate.slotPrice B n (.inr (.inr 1)) X + localChecks B n X := by
  simp only [first,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem lastEq (B : Base d) (n : ℕ) (X : CMatrix d) :
    last B n X = 4/25*(∑ i : Fin 4, Aggregate.slotPrice B n (.inr (.inl i)) X) + localChecks B n X := by
  simp only [last,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem sumEq (B : Base d) (n : ℕ) (X : CMatrix d) :
    first B n X + last B n X = Aggregate.node B n X + localChecks B n X := by
  rw [firstEq,lastEq,Aggregate.nodeApply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have e : (∑ i : Fin 4, Aggregate.factor (.inr (.inl i)) * Aggregate.slotPrice B n (.inr (.inl i)) X) =
      4/25 * ∑ i : Fin 4, Aggregate.slotPrice B n (.inr (.inl i)) X := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => rfl
  have t (f : Fin 2 → ℝ) : ∑ i, f i = f 0 + f 1 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero];rfl
  rw [e,t,checksEq]
  norm_num only [Aggregate.factor,if_true,if_pos rfl,if_neg (by decide : (1:Fin 2) ≠ 0)]
  ring

variable [NeZero d]

theorem ordPos (B : Base d) (hp : 0 ≤ X) : 0 ≤ ∑ j, ∑ i, spot B j i X :=
  sum_nonneg fun j _ => sum_nonneg fun i _ => spotPos B hp j i

theorem checkPos (B : Base d) (n : ℕ) (hp : 0 ≤ X) : 0 ≤ localChecks B n X := by
  rw [checksEq]
  exact add_nonneg (mul_nonneg (by norm_num) (Aggregate.slotPositive B n _ hp)) (ordPos B hp)

theorem firstPos (B : Base d) (n : ℕ) (hp : 0 ≤ X) : 0 ≤ first B n X := by
  rw [firstEq]
  exact add_nonneg (add_nonneg (sum_nonneg fun _ _ => Aggregate.slotChargePos B n hp _)
    (Aggregate.slotPositive B n _ hp)) (checkPos B n hp)

theorem lastPos (B : Base d) (n : ℕ) (hp : 0 ≤ X) : 0 ≤ last B n X := by
  rw [lastEq]
  exact add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Aggregate.slotPositive B n _ hp))
    (checkPos B n hp)

theorem readFirst (hp : 0 ≤ X) (f : first B n X ≤ q^2) :
    (∀ i : Fin 3, Aggregate.factor (.inl i) * Aggregate.slotPrice B n (.inl i) X ≤ q^2) ∧
    Aggregate.slotPrice B n (.inr (.inr 1)) X ≤ q^2 ∧ localChecks B n X ≤ q^2 := by
  rw [firstEq] at f
  have l := sum_nonneg (s:=univ) fun i _ => Aggregate.slotChargePos B n hp (.inl i)
  have r := Aggregate.slotPositive B n (.inr (.inr 1)) hp
  have h := checkPos B n hp
  refine ⟨fun i => ?_,by linarith only [f,l,h],by linarith only [f,l,r]⟩
  exact (single_le_sum (f:=fun j => Aggregate.factor (.inl j) * Aggregate.slotPrice B n (.inl j) X)
    (fun j _ => Aggregate.slotChargePos B n hp _) (mem_univ i)).trans (by linarith only [f,r,h])

theorem readLast (hp : 0 ≤ X) (f : last B n X ≤ q^2) :
    (∑ i : Fin 4, Aggregate.slotPrice B n (.inr (.inl i)) X) ≤ 25/4*q^2 ∧ localChecks B n X ≤ q^2 := by
  rw [lastEq] at f
  have l := sum_nonneg (s:=univ) fun i _ => Aggregate.slotPositive B n (.inr (.inl i)) hp
  exact ⟨by linarith only [f,checkPos B n hp],by linarith only [f,l]⟩

theorem readChecks (hp : 0 ≤ X) (hu : X ≤ 1) (hq : 0 ≤ q) (h : localChecks B n X ≤ q^2) :
    Orders B q X ∧ Passed X q (smallTest B) := by
  rw [checksEq] at h
  constructor
  · intro j i
    exact (single_le_sum (f:=fun i => spot B j i X)
      (fun i _ => spotPos B hp j i) (mem_univ i)).trans
      ((single_le_sum (f:=fun j => ∑ i, spot B j i X)
        (fun j _ => sum_nonneg fun i _ => spotPos B hp j i) (mem_univ j)).trans
        (by linarith only [h,Aggregate.slotPositive B n (.inr (.inr 0)) hp]))
  · rw [Aggregate.slotTip,tipTime,if_pos rfl,track_zero] at h
    apply extras_bound B hp hu hq
    linarith only [h,ordPos B hp]

#print axioms sumEq
#print axioms readChecks
end
end MIPStar.Connes.Phase3Obstruction.Credit
