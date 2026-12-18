module

public import Connes.OneMatch.Peak

@[expose] public section
/-! Orthogonal assembly of all chosen high modes into one test. -/
namespace MIPStar.Connes.OneMatch

open Matrix ThomGame.Analysis Crown Finset
open Terminal (Window)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ}
    {A B X Y V : CMatrix m} {δ b g : ℝ}

variable {I : Type*} [Fintype I]

theorem energy_sum (A X : I → CMatrix m)
    (ha : ∀ i, IsStarProjection (A i)) (hl : Pairwise fun i j => A i * A j = 0)
    (hx : ∀ i, A i * X i = X i) (hc : ∀ i j, Commute (A i) (W j).val) :
    matrixCoordinateEnergy W (∑ i, X i) = ∑ i, matrixCoordinateEnergy W (X i) := by
  simp only [matrixCoordinateEnergy,← Finset.mul_sum]
  congr 1
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i : I => fun j : Fin h =>
    hsNorm ((W j).val*X i-X i*(W j).val)^2)]
  apply sum_congr rfl
  intro j _
  rw [Finset.mul_sum,Finset.sum_mul,←sum_sub_distrib]
  apply matrixOrthogonalRectangles_sum_hsNorm_sq A _ ha hl
  intro i
  rw [mul_sub,←Matrix.mul_assoc,(hc i j).eq,Matrix.mul_assoc,hx,←Matrix.mul_assoc,hx]

variable [NeZero m] [NeZero h]

end
end MIPStar.Connes.OneMatch
