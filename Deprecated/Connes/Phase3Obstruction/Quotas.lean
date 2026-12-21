import Deprecated.Connes.Phase3Obstruction.Levels

/-! Keep a geometric schedule of charges under passage through a
block or a projection. Shift the number of remaining cycles exactly. -/
namespace MIPStar.Connes.Phase3Obstruction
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

omit [NeZero d] in
theorem singleFee (k : ℕ) (x : ℝ) (h : levelFee k * x ≤ q^2) :
    x ≤ (level k * q)^2 := by
  rw [levelFee,one_div,inv_mul_le_iff₀ (sq_pos_of_pos (levelPos _))] at h
  rwa [mul_pow]

omit [NeZero d] in
theorem allFees (g : ℕ → ℝ) (hp : ∀ j, 0 ≤ g j)
    (h : ∑ j : Fin (k+1), levelFee (k-j.val) * g j.val ≤ q^2) (i : ℕ) (hi : i ≤ k) :
    g i ≤ (level (k-i)*q)^2 := by
  let f (j : Fin (k+1)) := levelFee (k-j.val) * g j.val
  have v : ∀ j, 0 ≤ f j := fun j => mul_nonneg (levelBase _).1 (hp _)
  let z : Fin (k+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have u : f z ≤ q^2 := (single_le_sum (f:=f) (fun j _ => v j) (mem_univ z)).trans h
  exact singleFee (q:=q) (k-i) (g i) u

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

#print axioms quotasOutlay
#print axioms Quotas.after
end
end MIPStar.Connes.Phase3Obstruction
