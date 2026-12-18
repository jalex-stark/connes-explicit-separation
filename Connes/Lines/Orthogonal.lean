module

public import Connes.Lines.Witness

@[expose] public section
/-! FINITE2.md §6. Orthogonality on disjoint final supports. -/
namespace MIPStar.Connes.Lines

open ThomGame.Analysis Crown Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {I : Type*} [Fintype I]

theorem orthogonal_sum (A X Y : I → CMatrix m) (ha : ∀ i, IsStarProjection (A i))
    (ho : Pairwise fun i j => A i * A j = 0)
    (hx : ∀ i, A i * X i = X i) (hy : ∀ i, A i * Y i = Y i) :
    (metric m).dot (∑ i, X i) (∑ i, Y i) = ∑ i, (metric m).dot (X i) (Y i) := by
  classical
  rw [metric_complex,star_sum,Finset.sum_mul,normalizedTrace_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  have h : star (X i) * A i = star (X i) := by
    simpa only [StarMul.star_mul,(ha i).isSelfAdjoint.star_eq] using congrArg star (hx i)
  rw [metric_complex,← h,mul_assoc,matrixCorner_sum_block_left _ _ ho hy i,h]

theorem orthogonal_le (A X Y : I → CMatrix m) (ha : ∀ i, IsStarProjection (A i))
    (ho : Pairwise fun i j => A i * A j = 0)
    (hx : ∀ i, A i * X i = X i) (hy : ∀ i, A i * Y i = Y i)
    (hl : ∀ i, hsNorm (X i) ≤ hsNorm (Y i)) :
    hsNorm (∑ i, X i) ≤ hsNorm (∑ i, Y i) := by
  classical
  apply (sq_le_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp
  rw [matrixOrthogonalRectangles_sum_hsNorm_sq _ _ ha ho hx,
    matrixOrthogonalRectangles_sum_hsNorm_sq _ _ ha ho hy]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (hsNorm_nonneg _) (hl i) 2

#print axioms orthogonal_le

end
end MIPStar.Connes.Lines
