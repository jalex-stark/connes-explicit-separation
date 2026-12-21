import Connes.Phase3Obstruction.ModelInvoice

/-! Split a unit's charges into those at its initial point and
those at the result. Some endpoint and order charges are paid
twice to retain the simple tests at recuts. -/
namespace MIPStar.Connes.Phase3Obstruction.Brisk
open Credit (localChecks checkPos readChecks)
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 790000
set_option maxRecDepth 12000
noncomputable section
variable {d n : ℕ} {B : Base d} {X : CMatrix d} {q : ℝ}

def first (B : Base d) (n : ℕ) : Charge d :=
  (∑ i : Fin 3, Aggregate.factor (.inl i) • Aggregate.slotPrice B n (.inl i)) +
  Aggregate.slotPrice B n (.inr (.inr 1)) + (1/9:ℝ) • localChecks B n

def last (B : Base d) (n : ℕ) : Charge d :=
  (4/25:ℝ) • (∑ i : Fin 4, Aggregate.slotPrice B n (.inr (.inl i))) + (1/9:ℝ) • localChecks B n

theorem firstEq (B : Base d) (n : ℕ) (X : CMatrix d) :
    first B n X = (∑ i : Fin 3, Aggregate.factor (.inl i) * Aggregate.slotPrice B n (.inl i) X) +
      Aggregate.slotPrice B n (.inr (.inr 1)) X + 1/9 * localChecks B n X := by
  simp only [first,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem lastEq (B : Base d) (n : ℕ) (X : CMatrix d) :
    last B n X = 4/25*(∑ i : Fin 4, Aggregate.slotPrice B n (.inr (.inl i)) X) + 1/9 * localChecks B n X := by
  simp only [last,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

variable [NeZero d]

theorem firstPos (B : Base d) (n : ℕ) (hp : 0 ≤ X) : 0 ≤ first B n X := by
  rw [firstEq]
  exact add_nonneg (add_nonneg (sum_nonneg fun _ _ => Aggregate.slotChargePos B n hp _)
    (Aggregate.slotPositive B n _ hp)) (mul_nonneg (by norm_num) (checkPos B n hp))

theorem lastPos (B : Base d) (n : ℕ) (hp : 0 ≤ X) : 0 ≤ last B n X := by
  rw [lastEq]
  exact add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Aggregate.slotPositive B n _ hp))
    (mul_nonneg (by norm_num) (checkPos B n hp))

theorem readFirst (hp : 0 ≤ X) (f : first B n X ≤ q^2) :
    (∀ i : Fin 3, Aggregate.factor (.inl i) * Aggregate.slotPrice B n (.inl i) X ≤ q^2) ∧
    Aggregate.slotPrice B n (.inr (.inr 1)) X ≤ q^2 ∧ localChecks B n X ≤ (3*q)^2 := by
  rw [firstEq] at f
  have l := sum_nonneg (s:=univ) fun i _ => Aggregate.slotChargePos B n hp (.inl i)
  have r := Aggregate.slotPositive B n (.inr (.inr 1)) hp
  have h := checkPos B n hp
  refine ⟨fun i => ?_,by linarith only [f,l,h],by linarith only [f,l,r]⟩
  exact (single_le_sum (f:=fun j => Aggregate.factor (.inl j) * Aggregate.slotPrice B n (.inl j) X)
    (fun j _ => Aggregate.slotChargePos B n hp _) (mem_univ i)).trans (by linarith only [f,r,h])

theorem readLast (hp : 0 ≤ X) (f : last B n X ≤ q^2) :
    (∑ i : Fin 4, Aggregate.slotPrice B n (.inr (.inl i)) X) ≤ 25/4*q^2 ∧ localChecks B n X ≤ (3*q)^2 := by
  rw [lastEq] at f
  have l := sum_nonneg (s:=univ) fun i _ => Aggregate.slotPositive B n (.inr (.inl i)) hp
  exact ⟨by linarith only [f,checkPos B n hp],by linarith only [f,l]⟩

#print axioms readLast
end
end MIPStar.Connes.Phase3Obstruction.Brisk
