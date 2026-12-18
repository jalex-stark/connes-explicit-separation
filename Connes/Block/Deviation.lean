module

public import Connes.Block.Weights

@[expose] public section
/-! From finite mean-square error to all contractions, NORMALIZATION.md (2). -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {A : Alg d}

/-- Conjugation as a real-linear map. -/
def conjBy (v : M d) : M d →ₗ[ℝ] M d :=
  (LinearMap.mulRight ℝ vᴴ).comp (LinearMap.mulLeft ℝ v)

theorem conjBy_apply (v x : M d) : conjBy v x = v*x*vᴴ := rfl

theorem conjBy_pair (v x y : M d) : ip y (conjBy v x) = ip x (conjBy vᴴ y) := by
  rw [ip_comm, conjBy_apply, conjBy_apply, ip_right, ip_left,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc]

theorem conjBy_norm {v x : M d} (hv : ‖v‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖conjBy v x‖ ≤ 1 := hmul (hmul hv hx) (hadj hv)

theorem conjBy_mem {v x : M d} (hv : v ∈ A) (hx : x ∈ A) :
    conjBy v x ∈ A := A.mul_mem (A.mul_mem hv hx) (mem_adj hv)

theorem conjBy_adj (v x : M d) : (conjBy v x)ᴴ = conjBy v xᴴ := by
  simp only [conjBy_apply, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem conjBy_comp (v w x : M d) : conjBy (v*w) x = conjBy v (conjBy w x) := by
  simp only [conjBy_apply, conjTranspose_mul, Matrix.mul_assoc]

theorem conjBy_mul {v : M d} (hv : v ∈ unitary (M d)) (x y : M d) :
    conjBy v x * conjBy v y = conjBy v (x*y) := by
  simp only [conjBy_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc vᴴ v, unit_L hv, one_mul]

theorem conjBy_q {v : M d} (hv : v ∈ unitary (M d)) (x y : M d) :
    q (conjBy v x - conjBy v y) = q (x-y) := by
  rw [← map_sub, conjBy_apply, uconj_q hv]

variable [NeZero d]

/-- Squared distance of a conjugate to the algebra. -/
def err (A : Alg d) (v x : M d) := q (conjBy v x - E A (conjBy v x))

theorem err_best {b : M d} (hb : b ∈ A) (v x : M d) :
    err A v x ≤ q (conjBy v x - b) := E_best A hb _

theorem err_pair (A : Alg d) (v x : M d) :
    err A v x = ip x (conjBy vᴴ (conjBy v x - E A (conjBy v x))) := by
  rw [← conjBy_pair v, err, E_pyth, ip_comm, ip_sub, ip_self,
    ip_comm (conjBy v x), ← E_pair A (E_mem A (conjBy v x)), ip_self]

theorem err_prod (A : Alg d) {v b : M d} (hv : v ∈ unitary (M d))
    (hb : b ∈ unitary (M d)) (x : M d) (hx : ‖x‖ ≤ 1) :
    err A v x ≤ 2 * (err A v (x*b) + err A v b) := by
  let t := conjBy v (x*b)
  let s := conjBy v b
  have ht : ‖E A t‖ ≤ 1 :=
    E_contract A (conjBy_norm (unit_norm hv) (hmul hx (unit_norm hb)))
  have hs : ‖sᴴ‖ ≤ 1 := hadj (conjBy_norm (unit_norm hv) (unit_norm hb))
  have e : conjBy v x = t * sᴴ := by
    unfold t s
    rw [conjBy_adj, conjBy_mul hv, Matrix.mul_assoc, unit_R hb, mul_one]
  have h := err_best (A.mul_mem (E_mem A t) (mem_adj (E_mem A s))) v x
  rw [e] at h
  refine h.trans ((q_split _ (E A t * sᴴ) _).trans ?_)
  rw [← sub_mul, ← mul_sub, ← conjTranspose_sub]
  exact mul_le_mul_of_nonneg_left (add_le_add (q_mul_right _ hs)
    ((q_mul_left ht _).trans_eq (q_adj _))) (by norm_num)

namespace Frame

variable (F : Frame A)

/-- Haar-equivalent finite mean of the squared approximation error. -/
def D (v : M d) := ∑ i, F.w i * err A v (F.u i)

theorem D_nonneg (v : M d) : 0 ≤ F.D v :=
  sum_nonneg fun i _ => mul_nonneg (F.pos i) (q_pos _)

theorem mean_le {f : F.J → ℝ} {r : ℝ} (h : ∀ i, f i ≤ r) :
    ∑ i, F.w i * f i ≤ r := by
  have t := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (F.pos i)
  rwa [← Finset.sum_mul, F.total, one_mul] at t

theorem le_mean {f : F.J → ℝ} {r : ℝ} (h : ∀ i, r ≤ f i) :
    r ≤ ∑ i, F.w i * f i := by
  have t := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (F.pos i)
  rwa [← Finset.sum_mul, F.total, one_mul] at t

theorem D_le {v : M d} {r : ℝ} (h : ∀ x ∈ unitsOf A, err A v x ≤ r) : F.D v ≤ r :=
  F.mean_le (fun i => h _ (F.unit i))

theorem D_shift (v : M d) {a : M d} (ha : a ∈ unitsOf A) :
    ∑ i, F.w i * err A v (a * F.u i) = F.D v := by
  let T := (conjBy vᴴ).comp ((conjBy v) - (E A).comp (conjBy v))
  simp only [D,err_pair]
  exact F.left_pair T ha

theorem err_unit {v a : M d} (hv : v ∈ unitary (M d)) (ha : a ∈ unitsOf A) :
    err A v a ≤ 4 * F.D v := by
  have h := F.le_mean (fun i => err_prod A hv (F.unit i).2 a (unit_norm ha.2))
  simp only [mul_left_comm (F.w _) (2 : ℝ), mul_add, sum_add_distrib,
    ← Finset.mul_sum, D_shift F v ha] at h
  unfold D at *
  linarith

/-- Equation (2) for every contraction of the algebra. -/
theorem err_le {v a : M d} (hv : v ∈ unitary (M d)) (ha : a ∈ A) (hn : ‖a‖ ≤ 1) :
    err A v a ≤ 4 * F.D v := by
  obtain ⟨u,hu,w,hw,e⟩ := two_unitaries A ha hn
  let L := (conjBy v) - (E A).comp (conjBy v)
  have h : q ((1/2 : ℝ) • (L u + L w)) ≤ 4 * F.D v := by
    have h1 : q (L u) ≤ 4 * F.D v := F.err_unit hv hu
    have h2 : q (L w) ≤ 4 * F.D v := F.err_unit hv hw
    rw [q_mid]
    linarith only [h1,h2,q_pos (L u-L w)]
  rw [← map_add, e, ← two_smul ℝ, map_smul, smul_smul, one_div,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at h
  exact h

end Frame

#print axioms Frame.err_le

end
end MIPStar.Connes.Block
