module

public import Connes.Block.Stationary

@[expose] public section
/-! Compression and the total second moment in NORMALIZATION.md §6.2.
A single Pythagorean decomposition pays for both the outside corner and the
compressed commutator. Thus the bound also improves the constants in (8). -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {B : Alg d} (Q : Resolution B)

/-- Compression into pairwise orthogonal corners of the second partition. -/
def pinch (x : Q.I → M d) := ∑ k, Q.p k * x k * Q.p k

theorem pinch_R (x : Q.I → M d) (k : Q.I) :
    pinch Q x * Q.p k = Q.p k * x k * Q.p k := by
  rw [pinch, Finset.sum_mul, sum_eq_single k]
  · rw [Matrix.mul_assoc, Q.idem]
  · intro i _ hi
    rw [Matrix.mul_assoc, Q.orth i k hi, mul_zero]
  · exact fun h => False.elim (h (mem_univ _))

theorem pinch_L (x : Q.I → M d) (k : Q.I) :
    Q.p k * pinch Q x = Q.p k * x k * Q.p k := by
  rw [pinch, Finset.mul_sum, sum_eq_single k]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Q.idem]
  · intro i _ hi
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Q.orth k i hi.symm, zero_mul, zero_mul]
  · exact fun h => False.elim (h (mem_univ _))

theorem pinch_comm (x : Q.I → M d) (k : Q.I) :
    Q.p k * pinch Q x = pinch Q x * Q.p k := by rw [pinch_L,pinch_R]

theorem pinch_norm (x : Q.I → M d) (hx : ∀ i, ‖x i‖ ≤ 1) : ‖pinch Q x‖ ≤ 1 := by
  apply Q.norm_pieces (pinch_comm Q x)
  intro i
  rw [pinch_R]
  exact hmul (hmul (Q.norm i) (hx i)) (Q.norm i)

theorem pinch_adj (x : Q.I → M d) (hx : ∀ i, (x i)ᴴ = x i) : (pinch Q x)ᴴ = pinch Q x := by
  simp only [pinch,conjTranspose_sum,conjTranspose_mul,Q.adj,hx,Matrix.mul_assoc]

theorem pinch_q (x : Q.I → M d) : q (pinch Q x) ≤ ∑ k, q (x k * Q.p k) := by
  rw [← Q.sumR]
  apply sum_le_sum
  intro k _
  rw [pinch_R,Matrix.mul_assoc]
  exact q_mul_left (Q.norm _) _

theorem corner_pyth (k : Q.I) {t : M d} (ht : Q.p k * t = t) (s : M d) :
    q (t-Q.p k*s) + q s = q (t-s) + q (Q.p k*s) := by
  have he : ip t (Q.p k * s) = ip t s := by rw [ip_mul_left,Q.adj,ht]
  rw [q_expand,q_expand,← ip,← ip,he]
  ring

theorem pinch_corner {v : M d} (hv : Preserves Q v) (x : Q.I → M d) (k : Q.I) :
    q (bracket v (pinch Q x) * Q.p k) + q (x k * Q.p k) ≤
      q (bracket (v * Q.p k) (x k)) + q (pinch Q x * Q.p k) := by
  let t := v * (pinch Q x * Q.p k)
  let s := x k * Q.p k * v
  have ht : Q.p k * t = t := by
    unfold t
    rw [← Matrix.mul_assoc, ← hv.comm, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Q.p k) (pinch Q x), pinch_comm, Matrix.mul_assoc, Q.idem]
  have he : Q.p k * s = pinch Q x * Q.p k * v := by
    rw [pinch_R]
    simp only [s, Matrix.mul_assoc]
  have h1 : bracket v (pinch Q x) * Q.p k = t - Q.p k * s := by
    rw [bracket,sub_mul,he,Matrix.mul_assoc,Matrix.mul_assoc (pinch Q x),hv.comm]
    exact congrArg (t - ·) (Matrix.mul_assoc _ _ _).symm
  have h2 : bracket (v * Q.p k) (x k) * Q.p k = t - s := by
    rw [bracket,sub_mul,Matrix.mul_assoc (x k),Matrix.mul_assoc v (Q.p k) (Q.p k), Q.idem,
      hv.comm]
    simp only [t,s,pinch_R,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q.p k) v, ← hv.comm, Matrix.mul_assoc]
  have hs : q s = q (x k * Q.p k) := q_unit_right hv.unit _
  have hq : q (Q.p k*s) = q (pinch Q x * Q.p k) := by rw [he,q_unit_right hv.unit]
  rw [h1,← hs,corner_pyth Q k ht,← h2,hq]
  exact add_le_add_left (q_mul_right _ (Q.norm k)) _

/-- The outside-corner loss is jointly bounded with the compressed gradient. -/
theorem pinch_energy {v : M d} (hv : Preserves Q v) (x : Q.I → M d) :
    q (bracket v (pinch Q x)) + ∑ k, q (x k * Q.p k) ≤
      (∑ k, q (bracket (v * Q.p k) (x k))) + q (pinch Q x) := by
  have h := sum_le_sum (s := univ) fun k _ => pinch_corner Q hv x k
  rwa [sum_add_distrib,sum_add_distrib,Q.sumR,Q.sumR] at h

theorem pinch_gradient {v : M d} (hv : Preserves Q v) (x : Q.I → M d) :
    q (bracket v (pinch Q x)) ≤ ∑ k, q (bracket (v * Q.p k) (x k)) := by
  linarith only [pinch_energy Q hv x, pinch_q Q x]

theorem pinch_pair (x : Q.I → M d) (hx : ∀ i, ip (Q.p i) (x i) = 0)
    {z : M d} (hz : Q.scalar z) : ip z (pinch Q x) = 0 := by
  rw [pinch,ip_sum]
  apply sum_eq_zero
  intro k _
  obtain ⟨t,ht⟩ := hz k
  rw [ip_mul_right,Q.adj,ht,ip_smul_left,ip_mul_left,Q.adj,Q.idem,hx,mul_zero]

#print axioms pinch_energy
#print axioms pinch_pair

end
end MIPStar.Connes.Block
