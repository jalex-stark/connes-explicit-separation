module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Connes.Block.Frame
public import Connes.Block.Corners

@[expose] public section
/-! The normalized trace weight on each covariance block, NORMALIZATION.md §6.1.
We diagonalize the invariant covariance itself. The proof never chooses bases in
the multiplicity spaces. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {A : Alg d}

namespace Frame

variable (F : Frame A) (P : Resolution A)

theorem moment (x : M d) : ∑ a, F.w a * ip (F.u a) x ^ 2 = ip x (F.P x) := by
  simp only [F.P_pair, sq]

theorem moment_block (x : M d) (i : P.I) :
    ∑ a, F.w a * ip (P.p i * F.u a) x ^ 2 = ip (P.p i * x) (F.P (P.p i * x)) := by
  simp only [ip_left, P.adj, F.moment]

theorem P_block (x : M d) (i : P.I) : F.P (P.p i * x) = P.p i * F.P x := by
  rw [← F.P_E (P.p i*x), E_left A (P.mem i), F.P_left (A.mul_mem (P.mem i) (E_mem A x)),
    ← F.P_E x, F.P_left (E_mem A x), Matrix.mul_assoc]

/-- Cancellation of cross terms from different source blocks. -/
theorem split (x : M d) :
    ∑ i, ∑ a, F.w a * ip (P.p i * F.u a) x ^ 2 = ∑ a, F.w a * ip (F.u a) x ^ 2 := by
  rw [F.moment]
  calc
    _ = ∑ i, ip x (P.p i * F.P x) := by
      apply sum_congr rfl
      intro i _
      rw [F.moment_block, F.P_block, ip_left, P.adj, ← Matrix.mul_assoc, P.idem]
    _ = _ := by rw [← ip_sum, ← Finset.sum_mul, P.total, one_mul]

theorem weighted (i : P.I) {t : ℝ} (ht : F.P 1 * P.p i = t • P.p i) (x : M d) :
    ∑ a, F.w a * ip (P.p i * F.u a) x ^ 2 = t * q (P.p i * E A x) := by
  have em : P.p i * E A x ∈ A := A.mul_mem (P.mem _) (E_mem A _)
  rw [F.moment_block, ← F.P_E (P.p i*x), E_left A (P.mem i), F.P_right em,
    ← Matrix.mul_assoc, ht, smul_mul_assoc, ip_smul, ip_comm, ← E_pair A em,
    E_left A (P.mem i), ip_self]

theorem positive_weight (i : P.I) {t : ℝ} (ht : F.P 1 * P.p i = t • P.p i)
    (hn : P.p i ≠ 0) : 0 < t := by
  have he : ∃ a, 0 < F.w a := by
    by_contra! h
    have h' := sum_nonpos (s := univ) (fun a _ => h a)
    rw [F.total] at h'
    exact one_pos.not_ge h'
  obtain ⟨a,ha⟩ := he
  have hq : 0 < q (P.p i) := lt_of_le_of_ne (q_pos _) (Ne.symm (mt (q_eq_zero _).mp hn))
  have hp : 0 < ∑ b, F.w b * ip (P.p i * F.u b) (P.p i * F.u a) ^ 2 := by
    apply sum_pos' (fun b _ => mul_nonneg (F.pos b) (sq_nonneg _))
    refine ⟨a,mem_univ _,?_⟩
    rw [ip_self, q_unit_right (F.unit a).2]
    exact mul_pos ha (pow_pos hq _)
  rw [F.weighted P i ht, E_fix A (A.mul_mem (P.mem i) (F.unit a).1),
    ← Matrix.mul_assoc, P.idem, q_unit_right (F.unit a).2] at hp
  exact pos_of_mul_pos_left hp hq.le

end Frame

/-- A resolution on which the covariance is scalar with strictly positive weights.
Zero projections can be assigned any positive weight. -/
structure Weights (F : Frame A) where
  res : Resolution A
  c : res.I → ℝ
  pos : ∀ i, 0 < c i
  eig : ∀ i, F.P 1 * res.p i = c i • res.p i

theorem weights (F : Frame A) : Nonempty (Weights F) := by
  have h : F.P 1 ∈ Z A := memZ.mpr ⟨F.P_mem 1,F.P_central⟩
  obtain ⟨P,hP⟩ := spectral_resolution h F.P_adj
  have hs (i : P.I) : ∃ t : ℝ, 0 < t ∧ F.P 1 * P.p i = t • P.p i := by
    by_cases hi : P.p i = 0
    · exact ⟨1,one_pos,by rw [hi,mul_zero,smul_zero]⟩
    obtain ⟨t,ht⟩ := hP i
    exact ⟨t,F.positive_weight P i ht hi,ht⟩
  choose c hc he using hs
  exact ⟨⟨P,c,hc,he⟩⟩

namespace Weights

variable {F : Frame A} (W : Weights F)

/-- The logarithmic height up to an additive constant. -/
def height (i : W.res.I) := - Real.log (W.c i)

theorem ratio (i j : W.res.I) :
    Real.exp (W.height i - W.height j) = W.c j / W.c i := by
  rw [height, height, neg_sub_neg, Real.exp_sub, Real.exp_log (W.pos j),
    Real.exp_log (W.pos i)]

theorem moment (i : W.res.I) (x : M d) :
    ∑ a, F.w a * ip (W.res.p i * F.u a) x ^ 2 = W.c i * q (W.res.p i * E A x) :=
  F.weighted W.res i (W.eig i) x

end Weights

#print axioms weights
#print axioms Weights.moment

end
end MIPStar.Connes.Block
