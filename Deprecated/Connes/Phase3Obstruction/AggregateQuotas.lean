import Connes.Phase3Obstruction.AggregateQuotas
import Deprecated.Connes.Phase3Obstruction.AggregateFleet

/-! Declarations formerly in `Connes.Phase3Obstruction.AggregateQuotas` that no main theorem uses. -/

/-!
Apply the same geometric weights and order checks as Meter
and Quotas to the new slot prices.
-/
namespace MIPStar.Connes.Phase3Obstruction.Aggregate
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 540000
set_option maxRecDepth 12000
noncomputable section
variable {d n k : ℕ} {B : Base d} {D X : CMatrix d} {q θ : ℝ}

def node (B : Base d) (n : ℕ) : Charge d :=
  (∑ j : Slot, factor j • slotPrice B n j) + ∑ j, ∑ i, spot B j i

theorem nodeApply (B : Base d) (n : ℕ) (X : CMatrix d) : node B n X =
    (∑ j, factor j * slotPrice B n j X) + ∑ j, ∑ i, spot B j i X := by
  simp only [node,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

variable [NeZero d]

theorem nodePos (B : Base d) (n : ℕ) (hp : 0 ≤ X) : 0 ≤ node B n X := by
  rw [nodeApply]
  exact add_nonneg (sum_nonneg fun j _ => slotChargePos B n hp j)
    (sum_nonneg fun j _ => sum_nonneg fun i _ => spotPos B hp j i)

theorem nodeSlot (hp : 0 ≤ X) (h : node B n X ≤ q^2) (j : Slot) :
    factor j * slotPrice B n j X ≤ q^2 := by
  rw [nodeApply] at h
  exact (single_le_sum (f:=fun i => factor i * slotPrice B n i X)
    (fun i _ => slotChargePos B n hp i) (mem_univ j)).trans
      ((le_add_of_nonneg_right (sum_nonneg fun a _ => sum_nonneg fun i _ => spotPos B hp a i)).trans h)

theorem nodeOrders (hp : 0 ≤ X) (h : node B n X ≤ q^2) : Orders B q X := by
  rw [nodeApply] at h
  intro j i
  exact (single_le_sum (f:=fun i => spot B j i X)
    (fun i _ => spotPos B hp j i) (mem_univ i)).trans
    ((single_le_sum (f:=fun j => ∑ i, spot B j i X)
      (fun j _ => sum_nonneg fun i _ => spotPos B hp j i) (mem_univ j)).trans
      ((le_add_of_nonneg_left (sum_nonneg fun j _ => slotChargePos B n hp j)).trans h))

end

open AltPort Crown Weighted Hinge Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} {B : Base d} {X Y : CMatrix d} {a q t : ℝ}

def outlay (B : Base d) (n k : ℕ) : Charge d :=
  ∑ i : Fin (k+1), levelFee (k-i.val) • (node B n).comp
    ((Weighted.block B n ^ i.val).restrictScalars ℝ)

theorem outlayEq (B : Base d) (n k : ℕ) (X : CMatrix d) :
    outlay B n k X = ∑ i : Fin (k+1),
      levelFee (k-i.val) * node B n ((Weighted.block B n ^ i.val) X) := by
  simp only [outlay,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply]

def Quotas (B : Base d) (n k : ℕ) (q : ℝ) (X : CMatrix d) : Prop :=
  ∀ i ≤ k, node B n ((Weighted.block B n ^ i) X) ≤ (level (k-i)*q)^2

theorem Quotas.shift (h : Quotas B n k q X) (hi : i ≤ k) :
    Quotas B n (k-i) q ((Weighted.block B n ^ i) X) := by
  intro j hj
  have m := h (j+i) (by omega)
  rwa [pow_add,Module.End.mul_apply,show k-(j+i)=k-i-j by omega] at m

variable [NeZero d]

theorem outlayPos (B : Base d) (n k : ℕ) (hp : 0 ≤ X) :
    0 ≤ outlay B n k X := by
  rw [outlayEq]
  exact sum_nonneg fun i _ => mul_nonneg (levelBase _).1
    (nodePos B n (((sound_block B n).pow i.val).pos hp))

theorem quotasOutlay (hp : 0 ≤ X) (h : outlay B n k X ≤ q^2) : Quotas B n k q X := by
  rw [outlayEq] at h
  exact allFees (k:=k) (q:=q) (fun j => node B n ((Weighted.block B n ^ j) X))
    (fun j => nodePos B n (((sound_block B n).pow j).pos hp)) h

theorem Quotas.transfer (h : Quotas B n k q X) (hy : a • Y ≤ X) (ha : 0 < a)
    (hv : q^2 ≤ a*t^2) : Quotas B n k t Y := by
  intro i hi
  have z := ((sound_block B n).pow i).mono hy
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul] at z
  have u := nodePos B n (sub_nonneg.mpr z)
  rw [map_sub,map_smul,smul_eq_mul] at u
  apply (mul_le_mul_iff_right₀ ha).mp
  apply (sub_nonneg.mp u).trans ((h i hi).trans _)
  rw [mul_pow,mul_pow,mul_left_comm a]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

omit [NeZero d] in
theorem Quotas.fixed (h : Quotas B n k q X) :
    ∀ i ≤ k, node B n ((Weighted.block B n ^ i) X) ≤ (level k*q)^2 := by
  intro i hi
  apply (h i hi).trans
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (levelMono (Nat.sub_le _ _))) _) (sq_nonneg q)

theorem Quotas.fleet (h : Quotas B n k q X) (hp : 0 ≤ X) :
    Fleet B n k (level k*q) X := by
  intro i hi
  exact nodeSlot (((sound_block B n).pow i).pos hp) (h.fixed i hi)

theorem Quotas.ordered (h : Quotas B n k q X) (hp : 0 ≤ X) :
    Orders B (level k*q) X := by
  have t := h.fixed 0 (Nat.zero_le _)
  rw [pow_zero,Module.End.one_apply] at t
  exact nodeOrders hp t

theorem Quotas.after (h : Quotas B n k q X) (hp : 0 ≤ X) (hk : 1 ≤ k) :
    Orders B (level k*q) (Weighted.block B n X) := by
  have t := h.fixed 1 hk
  rw [pow_one] at t
  exact nodeOrders ((sound_block B n).pos hp) t

theorem Quotas.moved (h : Quotas B n k q X) (hp : 0 ≤ X) (hk : 1 ≤ k) :
    (∑ i : Fin 4, slotPrice B n (.inr (.inl i)) (Weighted.block B n X)) ≤
      25/4*(level k*q)^2 := by
  let Y := Weighted.block B n X
  have a := h.fixed 1 hk
  rw [pow_one,nodeApply,Fintype.sum_sum_type,Fintype.sum_sum_type] at a
  have hy : 0 ≤ Y := (sound_block B n).pos hp
  have e : (∑ i : Fin 4, factor (.inr (.inl i)) * slotPrice B n (.inr (.inl i)) Y) =
      4/25 * ∑ i : Fin 4, slotPrice B n (.inr (.inl i)) Y := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => rfl
  have l := sum_nonneg (s:=univ) fun i _ => slotChargePos B n hy (.inl i)
  have r := sum_nonneg (s:=univ) fun i _ => slotChargePos B n hy (.inr (.inr i))
  have s := sum_nonneg (s:=univ) fun i _ =>
    sum_nonneg (s:=univ) fun j _ => spotPos B hy i j
  unfold Y at e l r s
  linarith only [a,e,l,r,s]

#print axioms Quotas.moved
#print axioms quotasOutlay
#print axioms Quotas.after
end

end MIPStar.Connes.Phase3Obstruction.Aggregate
