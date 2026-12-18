module

public import Connes.Block.Deviation
public import Connes.DriftFlow

@[expose] public section
/-! The rectangular retained masses and their adjoint ratio, NORMALIZATION.md (3).
The two input and output central projections belong to the same resolution. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem swap_mean {α β : Type} [Fintype α] [Fintype β] (w : α → ℝ) (f : α → β → ℝ) :
    ∑ a, w a * ∑ b, f a b = ∑ b, ∑ a, w a * f a b := by
  simp only [Finset.mul_sum]
  exact sum_comm

theorem swap_two {α β : Type} [Fintype α] [Fintype β] (w : α → ℝ) (t : β → ℝ)
    (f : α → β → ℝ) :
    ∑ a, w a * ∑ b, t b * f a b = ∑ b, t b * ∑ a, w a * f a b := by
  rw [swap_mean]
  exact sum_congr rfl fun b _ => by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun a _ => mul_left_comm _ _ _

variable {d : ℕ} [NeZero d] {A : Alg d} {F : Frame A}

namespace Weights

variable (W : Weights F)

/-- Mass of a transition from i to j. -/
def mass (v : M d) (i j : W.res.I) := q (W.res.p j * v * W.res.p i)

/-- Squared norm retained in target block j for a particular algebra input. -/
def out (v : M d) (j : W.res.I) (x : M d) :=
  q (W.res.p j * E A (conjBy v x))

/-- Squared projected norm averaged over source block i. -/
def keep (v : M d) (i j : W.res.I) :=
  ∑ a, F.w a * W.out v j (W.res.p i * F.u a)

theorem mass_adj (v : M d) (i j : W.res.I) : W.mass vᴴ j i = W.mass v i j := by
  rw [mass, mass, ← q_adj, conjTranspose_mul, conjTranspose_mul, W.res.adj,
    W.res.adj, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem sum_mass (v : M d) : ∑ i, ∑ j, W.mass v i j = q v :=
  W.res.rectangles W.res _

theorem keep_nonneg (v : M d) (i j : W.res.I) : 0 ≤ W.keep v i j :=
  sum_nonneg fun a _ => mul_nonneg (F.pos a) (q_pos _)

theorem corner (v : M d) (i j : W.res.I) {a : M d} (ha : a ∈ A) :
    W.res.p j * E A (conjBy v (W.res.p i * a)) =
    E A (conjBy (W.res.p j*v*W.res.p i) a) := by
  have eq : conjBy (W.res.p j*v*W.res.p i) a =
      W.res.p j * conjBy v (W.res.p i*a) * W.res.p j := by
    simp only [conjBy_apply, conjTranspose_mul, W.res.adj, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc a, ← W.res.comm i ha, ← Matrix.mul_assoc (W.res.p i),
      ← Matrix.mul_assoc (W.res.p i) (W.res.p i) a, W.res.idem]
    simp only [Matrix.mul_assoc]
  rw [eq, E_right A _ (W.res.mem _), E_left A (W.res.mem _),
    Matrix.mul_assoc, ← W.res.comm j (E_mem A _), ← Matrix.mul_assoc, W.res.idem]

theorem keep_le {v : M d} (hv : v ∈ unitary (M d)) (i j : W.res.I) :
    W.keep v i j ≤ W.mass v i j := by
  apply F.mean_le
  intro a
  rw [out, W.corner v i j (F.unit a).1]
  let C := W.res.p j*v*W.res.p i
  have hc : ‖C‖ ≤ 1 := hmul (hmul (W.res.norm j) (unit_norm hv)) (W.res.norm i)
  exact (E_q A _).trans ((q_mul_right (C * F.u a) (hadj hc)).trans_eq
    (q_unit_right (F.unit a).2 C))

theorem out_formula (v : M d) (j : W.res.I) (x : M d) :
    W.c j * W.out v j x =
      ∑ b, F.w b * ip (W.res.p j * F.u b) (conjBy v x) ^ 2 :=
  (W.moment j _).symm

theorem keep_formula (v : M d) (i j : W.res.I) :
    W.c j * W.keep v i j =
      ∑ a, F.w a * ∑ b, F.w b *
        ip (W.res.p j * F.u b) (conjBy v (W.res.p i * F.u a)) ^ 2 := by
  rw [keep,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_left_comm, W.out_formula]

/-- The reverse projected rectangle has the transposed coefficient sum. -/
theorem keep_adjoint (v : M d) (i j : W.res.I) :
    W.c i * W.keep vᴴ j i = W.c j * W.keep v i j := by
  rw [keep_formula,keep_formula,swap_two]
  exact sum_congr rfl fun a _ => by
    congr 1
    exact sum_congr rfl fun b _ => by rw [conjBy_pair v]

/-- The exact forward-to-reverse normalization factor, (3). -/
theorem keep_ratio (v : M d) (i j : W.res.I) :
    W.keep vᴴ j i = Real.exp (W.height i - W.height j) * W.keep v i j := by
  rw [W.ratio, div_mul_eq_mul_div, eq_div_iff (W.pos i).ne', mul_comm]
  exact W.keep_adjoint v i j

theorem sum_keep_target (v : M d) (j : W.res.I) :
    ∑ i, W.keep v i j = ∑ a, F.w a * W.out v j (F.u a) := by
  apply mul_left_cancel₀ (W.pos j).ne'
  rw [Finset.mul_sum,Finset.mul_sum]
  conv_rhs =>
    arg 2
    ext a
    rw [mul_left_comm,W.out_formula]
  simp only [W.keep_formula]
  conv_lhs =>
    arg 2
    ext i
    rw [swap_two]
  conv_rhs => rw [swap_two]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← Finset.mul_sum]
  simp only [conjBy_pair v, F.split W.res]

/-- Decomposition of mean-square error into losses on the rectangles. -/
theorem loss {v : M d} (hv : v ∈ unitary (M d)) :
    F.D v = ∑ i, ∑ j, (W.mass v i j - W.keep v i j) := by
  have hk : ∑ i, ∑ j, W.keep v i j = ∑ a, F.w a * q (E A (conjBy v (F.u a))) := by
    rw [sum_comm]
    simp only [W.sum_keep_target]
    rw [← swap_mean]
    simp only [out, W.res.sumL]
  have h (a) : q (conjBy v (F.u a)) = 1 :=
    (uconj_q hv _).trans (q_unit (F.unit a).2)
  simp only [sum_sub_distrib, W.sum_mass, hk, q_unit hv, Frame.D, err, E_pyth,
    h, mul_sub, mul_one, F.total]

theorem bounds {v : M d} (hv : v ∈ unitary (M d)) (i j : W.res.I) :
    W.mass v i j * ConnesDrift.drop (W.height i) (W.height j) ≤ W.mass v i j - W.keep v i j ∧
    W.mass v i j - W.keep vᴴ j i ≤ W.mass v i j - W.keep v i j +
      W.mass v i j * ConnesDrift.drop (W.height j) (W.height i) :=
  ConnesDrift.retained (q_pos _) (W.keep_nonneg _ _ _) (W.keep_le hv _ _)
    ((W.keep_le (unit_adj hv) _ _).trans_eq (W.mass_adj _ _ _)) (W.keep_ratio _ _ _)

end Weights

#print axioms Weights.keep_ratio
#print axioms Weights.loss
#print axioms Weights.bounds

end
end MIPStar.Connes.Block
