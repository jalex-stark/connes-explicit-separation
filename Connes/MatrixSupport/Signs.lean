module

public import Connes.GyzInterface

/-!
# Finite signs and two-sided products

The lemma statements specialize the sign identities used in Gao, Yu and Zhi's
`FiniteRandomSigns` and `MatrixSignPinchingContraction`. These proofs use the
two-coordinate expectation formula from the finite interface and finite sums.
-/

@[expose] public section

namespace MIPStar.Connes.MatrixSupport

open AltPort Finset
open scoped BigOperators

variable {ι μ : Type*} {d : ℕ}

/-- The selected coordinate changes under the cube involution. -/
theorem finiteSignFlip_same (i : ι) (ε : ι → Bool) : finiteSignFlip i ε i = !(ε i) := by
  classical
  change (if i = i then !(ε i) else ε i) = _
  exact if_pos rfl

/-- The involution fixes every other coordinate. -/
theorem finiteSignFlip_other (i j : ι) (hji : j ≠ i) (ε : ι → Bool) :
    finiteSignFlip i ε j = ε j := by
  classical
  change (if j = i then !(ε j) else ε j) = _
  exact if_neg hji

variable [Fintype μ]

/-- Expand a product with a signed sum on either side without commuting any of the factors. -/
theorem matrixSignSum_sandwich (E : μ → CMatrix d) (ε : μ → Bool) (X : CMatrix d) :
    finiteSignSum E ε * X * finiteSignSum E ε =
      ∑ i, ∑ j, (finiteSign (ε i) * finiteSign (ε j)) • (E i * X * E j) := by
  unfold finiteSignSum
  rw [Finset.sum_mul, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul]

/-- Factoring a fixed matrix from a real-valued average. -/
theorem matrix_expect_real_smul [DecidableEq μ] (f : μ → ℝ) (X : CMatrix d) :
    (𝔼 i, f i • X) = (𝔼 i, f i) • X := by
  rw [expect, expect, smul_assoc, sum_smul]

/-- Averaging the two-sided product keeps precisely the diagonal pairs. -/
theorem matrixSignSum_expect_sandwich [DecidableEq μ] (E : μ → CMatrix d) (X : CMatrix d) :
    (𝔼 ε : μ → Bool, finiteSignSum E ε * X * finiteSignSum E ε) = matrixBlockPinch E X := by
  simp only [matrixSignSum_sandwich, expect_sum_comm, matrix_expect_real_smul,
    finiteSign_expect_mul, matrixBlockPinch]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · simp
  · exact fun j _ h => by simp [h.symm]
  · simp

end MIPStar.Connes.MatrixSupport
