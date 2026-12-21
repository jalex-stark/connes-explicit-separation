import Connes.ShearSharp.Final

/-! Declarations formerly in `Connes.ShearSharp.Final` that no main theorem uses. -/

/-! A finite Markov weak gap with quadratic tolerance for approximate
shear relations. The dimension and the tolerance are unrestricted. -/

namespace MIPStar.Connes.ShearSharp

open RootSOS Microstate ConnesRound ConnesALT AltPort Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

/-- A larger gap at the same tolerance. -/
theorem shear_weak_gap_high (U : Fin 6 → UnitaryMatrix d) {δ : ℝ}
    (he : 0 ≤ δ) (h : UnsignedLaws U δ) :
    FiniteMatrixWeakGap U (1/100) ((2^10 * δ)^2) :=
  shear_weak_gap_of_params U he h _ (1/32) _ (by norm_num) (by norm_num)

/-- A smaller root tolerance 512δ, still above the required 1/512 gap. -/
theorem shear_weak_gap_low (U : Fin 6 → UnitaryMatrix d) {δ : ℝ}
    (he : 0 ≤ δ) (h : UnsignedLaws U δ) :
    FiniteMatrixWeakGap U (1/256) ((2^9 * δ)^2) :=
  shear_weak_gap_of_params U he h _ (1/16) _ (by norm_num) (by norm_num)

#print axioms shear_weak_gap_high
#print axioms shear_weak_gap_low

end MIPStar.Connes.ShearSharp
