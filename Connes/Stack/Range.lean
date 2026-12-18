module

public import Connes.Stack.Column

@[expose] public section
/-! FINITE2 §4. The original summed ranges, with their dependent indices.
The two identities below identify the two projections at each rectangular
piece of the inclusion row. -/

namespace MIPStar.Connes.Stack

open ThomGame.Analysis Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d n : ℕ} {Q : Fin n → CMatrix d} (hQ : ∀ i, IsStarProjection (Q i))

/-- Projection onto the selected summand of the dependent sum. -/
noncomputable def label (i : Fin n) :
    Matrix (MatrixProjectionSumIndex hQ) (MatrixProjectionSumIndex hQ) ℂ :=
  matrixBlockLabel (κ := fun j => MatrixProjectionRangeIndex (hQ j)) i

/-- The selected rows of T have Gram matrix Q i. -/
theorem label_gram (i : Fin n) :
    (matrixProjectionColumn hQ)ᴴ * label hQ i * matrixProjectionColumn hQ = Q i := by
  ext j k
  rw [Matrix.mul_apply, Fintype.sum_sigma, sum_eq_single i]
  · simp only [label, matrixBlockLabel, Matrix.mul_diagonal, ite_true, mul_one]
    have he := congrArg (fun A : CMatrix d => A j k) (matrixProjectionFrame_final (hQ i))
    simpa only [Matrix.mul_apply, conjTranspose_apply, matrixProjectionColumn,
      matrixBlockColumn, star_star] using he
  · intro l _ hl
    simp only [label, matrixBlockLabel, Matrix.mul_diagonal, hl, ite_false, mul_zero,
      zero_mul, sum_const_zero]
  · simp

/-- On this summand the rows of T are orthonormal. -/
theorem label_rows (i : Fin n) :
    label hQ i * (matrixProjectionColumn hQ * (matrixProjectionColumn hQ)ᴴ) *
      label hQ i = label hQ i := by
  ext ⟨j,a⟩ ⟨k,b⟩
  simp only [label, matrixBlockLabel, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_apply]
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      have he := congrArg (fun A : Matrix (MatrixProjectionRangeIndex (hQ i))
          (MatrixProjectionRangeIndex (hQ i)) ℂ => A a b)
        (matrixProjectionFrame_initial (hQ i))
      simpa [Matrix.mul_apply, Matrix.one_apply, matrixProjectionColumn,
        matrixBlockColumn] using he
    · simp [hk, Ne.symm hk]
  · simp [hj]

#print axioms label_gram
#print axioms label_rows

end MIPStar.Connes.Stack
