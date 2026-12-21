import Connes.Lines.Orthogonal

/-! FINITE2.md §6. Sum the auxiliary equations and pairing inequalities. -/
namespace MIPStar.Connes.Lines

open AltPort Crown Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {I : Type*} [Fintype I]

theorem pool_pair (G : CMatrix m →ₗ[ℂ] CMatrix m) (A V X : I → CMatrix m)
    (ha : ∀ i, IsStarProjection (A i)) (hl : Pairwise fun i j => A i * A j = 0)
    (hv : ∀ i, A i * V i = V i) (hg : ∀ i, A i * G (V i) = G (V i))
    (hx : ∀ i, A i * X i = X i)
    (hw : ∀ i, hsNorm (V i)^2 / 32 ≤ (metric m).dot (G (V i)) (X i)) :
    hsNorm (∑ i, V i)^2 / 32 ≤ (metric m).dot (G (∑ i, V i)) (∑ i, X i) := by
  classical
  rw [map_sum,orthogonal_sum A _ _ ha hl hg hx,
    matrixOrthogonalRectangles_sum_hsNorm_sq A V ha hl hv,sum_div]
  exact sum_le_sum fun i _ => hw i

variable [NeZero m] [NeZero h] {W : Fin h → UnitaryMatrix m}

end
end MIPStar.Connes.Lines
