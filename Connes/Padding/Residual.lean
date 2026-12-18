module

public import Connes.Padding.Metric

@[expose] public section
/-! A large arbitrary complement is harmless because the physical
copy meets it in very little trace. -/
namespace MIPStar.Connes.Padding

open Matrix ThomGame.Analysis Bands Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

omit [NeZero m] in
theorem mass_sum {J : Type} [Fintype J] (X : J → CMatrix m) :
    mass (∑ i, X i) = ∑ i, mass (X i) := by
  simp only [mass,normalizedTrace_sum,Complex.re_sum]

end
end MIPStar.Connes.Padding
