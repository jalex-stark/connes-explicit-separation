module

public import Connes.RootSOS.Interface
public import Connes.RootSOS.Factor
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section
/-! KAZHDAN.md §2. The real part of the normalized Hilbert–Schmidt pairing.
The estimates even cover dimension zero, with the convention of Microstate.tr. -/

namespace MIPStar.Connes.RootSOS

open Microstate ConnesRound ConnesALT Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {d : ℕ}

/-- Real trace pairing in the ALT normalization. -/
def pair : Form (M d) := LinearMap.mk₂ ℝ (fun x y => tr (xᴴ * y))
  (fun _ _ _ => by simp only [conjTranspose_add, add_mul, tr_add])
  (fun _ _ _ => by
    simp only [conjTranspose_smul, star_trivial, smul_mul_assoc, tr_smul, smul_eq_mul])
  (fun _ _ _ => by simp only [mul_add, tr_add])
  (fun _ _ _ => by simp only [mul_smul_comm, tr_smul, smul_eq_mul])

theorem pair_eq (x y : M d) : pair x y = tr (xᴴ * y) := rfl

theorem pair_q (x : M d) : pair x x = q x := rfl

theorem pair_pos : Positive (pair (d := d)) where
  symm x y := by
    rw [pair_eq, pair_eq, ← tr_adj (xᴴ * y), conjTranspose_mul, conjTranspose_conjTranspose]
  nonneg x := q_pos x

/-- The normalized Hilbert–Schmidt seminorm. -/
def hs (x : M d) : ℝ := Real.sqrt (q x)

theorem hs_nonneg (x : M d) : 0 ≤ hs x := Real.sqrt_nonneg _

theorem hs_sq (x : M d) : hs x ^ 2 = q x := Real.sq_sqrt (q_pos x)

theorem hs_eq (x y : M d) : hs (x - y) = hs (y - x) := by rw [hs, hs, q_symm]

theorem hs_cs (x y : M d) : |pair x y| ≤ hs x * hs y := by
  have p (r : ℝ) : 0 ≤ q x * (r * r) + (2 * pair x y) * r + q y := by
    have h := pair_pos.nonneg (r • x + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, pair_pos.symm y x, pair_q] at h
    linarith only [h]
  have h := discrim_le_zero p
  unfold discrim at h
  apply le_of_sq_le_sq _ (mul_nonneg (hs_nonneg x) (hs_nonneg y))
  rw [sq_abs, mul_pow, hs_sq, hs_sq]
  linarith only [h]

theorem hs_tri (x y z : M d) : hs (x - z) ≤ hs (x - y) + hs (y - z) := by
  apply le_of_sq_le_sq _ (add_nonneg (hs_nonneg _) (hs_nonneg _))
  rw [hs_sq, show x - z = (x - y) - (z - y) by abel, q_expand,
    ← pair_eq, add_sq, hs_sq, hs_sq, q_symm y z, hs_eq y z]
  have e := (neg_le_abs _).trans (hs_cs (x-y) (z-y))
  linarith only [e]

theorem q_adjoint_right (u : unitary (M d)) (x : M d) : q (x * u.valᴴ) = q x :=
  q_right u⁻¹ x

/-- The distance used for all signed-law occurrences in a unitary word. -/
def uCost (d : ℕ) : Cost (unitary (M d)) where
  dist u v := hs (u.val - v.val)
  refl u := by simp [hs, q, tr_zero]
  symm u v := hs_eq _ _
  tri u v w := hs_tri _ _ _
  left a b c := by
    change hs (a.val * b.val - a.val * c.val) = hs _
    rw [← mul_sub, hs, hs, q_left]
  right a b c := by
    change hs (b.val * a.val - c.val * a.val) = hs _
    rw [← sub_mul, hs, hs, q_right]

theorem near_iff {ε : ℝ} (he : 0 ≤ ε) : (uCost d).Near ε = Close (d := d) ε := by
  funext a b
  apply propext
  change Real.sqrt (q (a.val - b.val)) ≤ ε ↔ q (a.val - b.val) ≤ ε ^ 2
  rw [Real.sqrt_le_iff, and_iff_right he]

/-- Passage from the usual eighteen test laws to all thirty-six signed laws
costs a factor of at most three in unsquared distance. -/
theorem signed_of_unsigned {u : Fin 6 → unitary (M d)} {ε : ℝ}
    (he : 0 ≤ ε) (h : UnsignedLaws u ε) : SignedLaws u (3*ε) := by
  rw [UnsignedLaws, ← near_iff he] at h
  rw [SignedLaws, ← near_iff (show 0 ≤ 3*ε by positivity)]
  exact fun i => (uCost d).signed he (h i)

/-- A columnwise formula for the real normalized trace. This uses the same
Euclidean column estimate as the GYZ matrix norm bounds. -/
theorem q_columns (x : M d) :
    q x = (∑ j, ∑ i, ‖x i j‖^2) / (d : ℝ) := by
  have e : (xᴴ * x).trace = ((∑ j, ∑ i, ‖x i j‖^2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
  rw [q, tr, e, Complex.ofReal_re, Fintype.card_fin]

theorem q_contract_left (x : M d) (hx : ‖x‖ ≤ 1) (y : M d) :
    q (x * y) ≤ q y := by
  rw [q_columns, q_columns]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun j _ => ?_
  let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i => y i j)
  let w : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i => (x * y) i j)
  have hv : ‖w‖ ≤ ‖v‖ :=
    (x.l2_opNorm_mulVec v).trans (mul_le_of_le_one_left (norm_nonneg _) hx)
  simpa only [EuclideanSpace.norm_sq_eq, v, w] using
    (pow_le_pow_left₀ (norm_nonneg _) hv 2)

theorem hs_contraction (x : M d) (hx : ‖x‖ ≤ 1) : hs x ≤ 1 := by
  rcases isEmpty_or_nonempty (Fin d) with h | h
  · have e : x = 0 := Subsingleton.elim _ _
    simp [hs, q, e, tr_zero]
  · have ht := q_contract_left x hx 1
    have e : q (1 : M d) = 1 := by rw [q, conjTranspose_one, one_mul, tr_one]
    rw [mul_one, e] at ht
    rw [hs, Real.sqrt_le_iff, one_pow]
    exact ⟨by norm_num, ht⟩

theorem q_contract_right (x : M d) (hx : ‖x‖ ≤ 1) (y : M d) :
    q (y * x) ≤ q y := by
  have h : ‖xᴴ‖ ≤ 1 := by
    change ‖star x‖ ≤ 1
    rwa [norm_star]
  rw [← q_adj, conjTranspose_mul, ← q_adj y]
  exact q_contract_left xᴴ h yᴴ

#print axioms signed_of_unsigned
#print axioms hs_cs
#print axioms q_contract_right

end
end MIPStar.Connes.RootSOS
