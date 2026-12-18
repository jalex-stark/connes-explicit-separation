module

public import Connes.Block.Resolution

@[expose] public section
/-! Orthogonal corners and operator bounds for the noncommuting partition argument.
All sums below use the normalized trace on the original matrix algebra. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {A B : Alg d}

theorem norm_of_gram {x : M d} (h : xᴴ * x ≤ 1) : ‖x‖ ≤ 1 := by
  letI := operator d
  have hx := (CStarAlgebra.norm_le_one_iff_of_nonneg (xᴴ*x)
    (posSemidef_conjTranspose_mul_self x).nonneg).mpr h
  rwa [← star_eq_conjTranspose, CStarRing.norm_star_mul_self, ← sq,
    sq_le_one_iff₀ (norm_nonneg _)] at hx

namespace Resolution

variable (P : Resolution A)

theorem qL (i : P.I) (x : M d) : q (P.p i*x) = ip x (P.p i*x) := by
  rw [← ip_self, ip_left, P.adj, ← Matrix.mul_assoc, P.idem]

theorem qR (i : P.I) (x : M d) : q (x*P.p i) = ip x (x*P.p i) := by
  rw [← ip_self, ip_right, P.adj, Matrix.mul_assoc, P.idem]

theorem qP (i : P.I) : q (P.p i) = tr (P.p i) := by rw [q, P.adj, P.idem]

theorem sumL (x : M d) : ∑ i, q (P.p i * x) = q x := by
  simp only [P.qL, ← ip_sum, ← Finset.sum_mul, P.total, one_mul, ip_self]

theorem sumR (x : M d) : ∑ i, q (x * P.p i) = q x := by
  simp only [P.qR, ← ip_sum, ← Finset.mul_sum, P.total, mul_one, ip_self]

theorem rectangles (Q : Resolution B) (x : M d) :
    ∑ i, ∑ j, q (Q.p j * x * P.p i) = q x := by
  rw [sum_comm]
  simp only [P.sumR, Q.sumL]

theorem overlap (Q : Resolution B) (i : P.I) (k : Q.I) :
    q (P.p i*Q.p k) = q (Q.p k * P.p i) := by
  rw [← q_adj, conjTranspose_mul, P.adj, Q.adj]

theorem overlap_ip (Q : Resolution B) (i : P.I) (k : Q.I) :
    q (P.p i*Q.p k) = ip (Q.p k) (P.p i) := by
  rw [P.qL, ip_mul_right, Q.adj, Q.idem]

theorem complement (i : P.I) (x : M d) :
    q (x - P.p i*x) + q (P.p i*x) = q x := by
  rw [q_expand, ← ip, ← P.qL]
  ring

theorem piece_norm (i : P.I) {x : M d} (hx : ‖x‖ ≤ 1) (h : x*P.p i = x) :
    xᴴ*x ≤ P.p i := by
  have h1 := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (gram_le hx))
  have h2 := (h1.conjTranspose_mul_mul_same (P.p i)).nonneg
  have he : (P.p i)ᴴ * xᴴ = xᴴ := by rw [← conjTranspose_mul,h]
  rw [mul_sub, sub_mul, mul_one, ← Matrix.mul_assoc (P.p i)ᴴ xᴴ, he,
    Matrix.mul_assoc, h, P.adj, P.idem] at h2
  exact sub_nonneg.mp h2

/-- A block-diagonal matrix is contractive if its individual blocks are. -/
theorem norm_pieces {x : M d} (hc : ∀ i, P.p i*x = x*P.p i)
    (hn : ∀ i, ‖x*P.p i‖ ≤ 1) : ‖x‖ ≤ 1 := by
  have h (i) : xᴴ*x*P.p i ≤ P.p i := by
    have h' := P.piece_norm i (hn i) (by rw [Matrix.mul_assoc, P.idem])
    rw [← hc i] at h'
    rw [conjTranspose_mul, P.adj, Matrix.mul_assoc, ← Matrix.mul_assoc (P.p i),
      P.idem, hc] at h'
    simpa only [Matrix.mul_assoc] using h'
  apply norm_of_gram
  have ht := sum_le_sum (s := univ) fun i _ => h i
  rwa [← Finset.mul_sum, P.total, mul_one] at ht

/-- Real linear combination of orthogonal central blocks. -/
def diag (h : P.I → ℝ) := ∑ i, h i • P.p i

theorem diag_mem (h : P.I → ℝ) : P.diag h ∈ A :=
  A.sum_mem fun _ _ => mem_smul (P.mem _) _

theorem diag_adj (h : P.I → ℝ) : (P.diag h)ᴴ = P.diag h := by
  simp only [diag, conjTranspose_sum, conjTranspose_smul, star_trivial, P.adj]

theorem diag_L (h : P.I → ℝ) (i : P.I) : P.p i * P.diag h = h i • P.p i := by
  rw [diag, Finset.mul_sum, sum_eq_single i]
  · rw [mul_smul_comm,P.idem]
  · intro j _ hj
    rw [mul_smul_comm,P.orth i j hj.symm,smul_zero]
  · exact fun he => False.elim (he (mem_univ _))

theorem diag_R (h : P.I → ℝ) (i : P.I) : P.diag h * P.p i = h i • P.p i := by
  rw [← P.comm i (P.diag_mem h), P.diag_L]

theorem diag_norm (h : P.I → ℝ) (hn : ∀ i, |h i| ≤ 1) : ‖P.diag h‖ ≤ 1 := by
  apply P.norm_pieces (fun i => P.comm i (P.diag_mem h))
  intro i
  rw [diag_R, norm_smul, Real.norm_eq_abs]
  exact mul_le_one₀ (hn _) (norm_nonneg _) (P.norm _)

theorem diag_unit (h : P.I → ℝ) (hh : ∀ i, h i * h i = 1) :
    P.diag h ∈ unitary (M d) := by
  have e : P.diag h * P.diag h = 1 := by
    calc
      P.diag h * P.diag h = ∑ i, P.diag h * P.diag h * P.p i := by
        rw [← Finset.mul_sum, P.total, mul_one]
      _ = 1 := by
        simp only [Matrix.mul_assoc, P.diag_R, mul_smul_comm, smul_smul, hh, one_smul, P.total]
  constructor <;> rw [star_eq_conjTranspose, P.diag_adj, e]

theorem diag_q (h : P.I → ℝ) (x : M d) :
    q (P.diag h * x) = ∑ i, q (P.p i * x) * h i ^ 2 := by
  rw [← P.sumL]
  exact sum_congr rfl fun i _ => by
    rw [← Matrix.mul_assoc, P.diag_L, smul_mul_assoc, q_smul, mul_comm]

theorem diag_ip (h : P.I → ℝ) (x : M d) :
    ip x (P.diag h) = ∑ i, ip x (P.p i) * h i := by
  rw [diag, ip_sum]
  exact sum_congr rfl fun i _ => by rw [ip_smul,mul_comm]

end Resolution

#print axioms Resolution.norm_pieces
#print axioms Resolution.diag_q

end
end MIPStar.Connes.Block
