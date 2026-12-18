module

public import Connes.Block.Signs

@[expose] public section
/-! Two conditional marginals, clipped height differences, and the resulting
squared-cost estimates in NORMALIZATION.md §§2 and 6.2. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound ConnesDrift Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {A B : Alg d} (Q : Resolution B)

/-- A unitary preserving each block of the second algebra. -/
structure Preserves (v : M d) : Prop where
  unit : v ∈ unitary (M d)
  comm : ∀ k, v * Q.p k = Q.p k * v

theorem preserves_one : Preserves Q 1 :=
  ⟨(unitary _).one_mem,fun k => by rw [one_mul,mul_one]⟩

theorem preserves_unit {v : M d} (hv : v ∈ unitsOf B) : Preserves Q v :=
  ⟨hv.2,fun k => (Q.comm k hv.1).symm⟩

variable [NeZero d] {F : Frame A} (W : Weights F)

/-- Conditional mass for labels of the first algebra under a fixed second block. -/
def m (k : Q.I) (i : W.res.I) := q (W.res.p i * Q.p k)

theorem marginalL {v : M d} (hv : Preserves Q v) (k : Q.I) (i : W.res.I) :
    ∑ j, W.mass (v * Q.p k) i j = m Q W k i := by
  simp only [Weights.mass,Matrix.mul_assoc,W.res.sumL,q_unit_left hv.unit]
  exact (W.res.overlap Q i k).symm

theorem marginalR {v : M d} (hv : Preserves Q v) (k : Q.I) (j : W.res.I) :
    ∑ i, W.mass (v * Q.p k) i j = m Q W k j := by
  simp only [Weights.mass,W.res.sumR,hv.comm,← Matrix.mul_assoc,q_unit_right hv.unit,m]

theorem marginal_costL {v : M d} (hv : Preserves Q v) (k : Q.I) (g : W.res.I → ℝ) :
    cost W (v * Q.p k) (fun i _ => g i) = ∑ i, m Q W k i * g i := by
  simp only [cost,← Finset.sum_mul,marginalL Q W hv]

theorem marginal_costR {v : M d} (hv : Preserves Q v) (k : Q.I) (g : W.res.I → ℝ) :
    cost W (v * Q.p k) (fun _ j => g j) = ∑ j, m Q W k j * g j := by
  rw [cost,sum_comm]
  simp only [← Finset.sum_mul,marginalR Q W hv]

/-- Real block value used in the clipped statistic. -/
def hval (c : ℝ) (i : W.res.I) := clip (W.height i - c)

/-- Central contraction in A for a specified threshold. -/
def H (c : ℝ) := W.res.diag (hval W c)

theorem H_norm (c : ℝ) : ‖H W c‖ ≤ 1 :=
  W.res.diag_norm _ (fun _ => abs_le.mpr ⟨lo _,hi _⟩)

theorem H_adj (c : ℝ) : (H W c)ᴴ = H W c := W.res.diag_adj _

theorem H_sq (k : Q.I) (c : ℝ) :
    ∑ i, m Q W k i * hval W c i ^ 2 = q (H W c * Q.p k) :=
  (W.res.diag_q _ _).symm

theorem H_rect (v : M d) (i j : W.res.I) (c : ℝ) :
    W.res.p j * bracket v (H W c) * W.res.p i =
      (hval W c i - hval W c j) • (W.res.p j * v * W.res.p i) := by
  rw [bracket, H, mul_sub, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc v,
    W.res.diag_R, ← Matrix.mul_assoc (W.res.p j) (W.res.diag _), W.res.diag_L,
    mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    ← Matrix.mul_assoc (W.res.p j) v, ← sub_smul]

theorem H_gradient (v : M d) (c : ℝ) :
    q (bracket v (H W c)) =
      cost W v (fun i j => (hval W c i - hval W c j)^2) := by
  rw [← W.res.rectangles W.res, cost]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [H_rect, q_smul, mul_comm]
    rfl

/-- Conditional flow from the mass of individual noncommuting rectangles. -/
def conditional {v : M d} (hv : Preserves Q v) (k : Q.I) (c : ℝ) :
    Flow (W.res.I × W.res.I) where
  w e := W.mass (v * Q.p k) e.1 e.2
  x e := W.height e.1
  y e := W.height e.2
  c _ := c
  pos _ := q_pos _
  balance := by
    rw [Fintype.sum_prod_type]
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr ((marginal_costL Q W hv k (hval W c)).trans
      (marginal_costR Q W hv k (hval W c)).symm)

theorem gradient_local {v : M d} (hv : Preserves Q v) (k : Q.I) (c : ℝ) :
    q (bracket (v * Q.p k) (H W c)) ≤
      12 * cost W (v * Q.p k) (fun i j => drop (W.height i) (W.height j)) := by
  rw [H_gradient]
  have h := (conditional Q W hv k c).gradient
  simp only [Flow.down,Fintype.sum_prod_type] at h
  exact h

theorem reverse_local {v : M d} (hv : Preserves Q v) (k : Q.I) (c : ℝ) :
    cost W (v * Q.p k) (fun i j => drop (W.height j) (W.height i)) ≤
      3 * cost W (v * Q.p k) (fun i j => drop (W.height i) (W.height j)) +
      2 * q (H W c * Q.p k) := by
  have h := (conditional Q W hv k c).reverse
  simp only [Flow.up,Flow.down,Fintype.sum_prod_type] at h
  have hl : cost W (v * Q.p k) (fun i _ => hval W c i ^ 2) = q (H W c * Q.p k) :=
    (marginal_costL Q W hv k _).trans (H_sq Q W k c)
  have hr : cost W (v * Q.p k) (fun _ j => hval W c j ^ 2) = q (H W c * Q.p k) :=
    (marginal_costR Q W hv k _).trans (H_sq Q W k c)
  rw [two_mul, ← add_assoc, ← hr]
  conv_rhs => lhs; rhs; rw [hr, ← hl]
  exact h

#print axioms marginalL
#print axioms marginalR
#print axioms gradient_local
#print axioms reverse_local

end
end MIPStar.Connes.Block
