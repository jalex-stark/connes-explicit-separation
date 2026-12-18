module

public import Connes.ShearSharp.Clip
public import Connes.GyzInterface

@[expose] public section
/-! A finite Markov weak gap with quadratic tolerance for approximate
shear relations. The dimension and the tolerance are unrestricted. -/

namespace MIPStar.Connes.ShearSharp

open RootSOS Microstate ConnesRound ConnesALT ThomGame.Analysis Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

/-- The displacement form before the scalar Young inequality. -/
theorem mixed_gap (U : Fin 6 → UnitaryMatrix d) {δ : ℝ}
    (he : 0 ≤ δ) (h : UnsignedLaws U δ) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    269/24000 * matrixCoordinateEnergy U X ≤
      hsNorm (X - matrixLazyMarkov U X)^2 + 62 * δ * Real.sqrt (matrixCoordinateEnergy U X) := by
  have ht := orbit_sharp U he h X hX
  have e (Y : CMatrix d) : q ((24 : ℝ) • Y) = 576 * q Y := by
    simp only [q, conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, tr_smul]
    ring
  have hE : (∑ j, q (bracket (U j).val X)) = 24 * matrixCoordinateEnergy U X := by
    simp only [port_energy, energy, Nat.cast_ofNat]
    ring
  rw [e, hE] at ht
  rw [port_markov, port_hs_sq]
  linarith only [ht, mul_nonneg he (Real.sqrt_nonneg (matrixCoordinateEnergy U X))]

/-- The tradeoff is uniform in the test dimension and the relation tolerance.
Any choices with λ + ρ² ≤ 269/24000 and ρc ≥ 31 are valid. -/
theorem shear_weak_gap_of_params (U : Fin 6 → UnitaryMatrix d) {δ : ℝ}
    (he : 0 ≤ δ) (h : UnsignedLaws U δ) (lam ρ c : ℝ)
    (hl : lam + ρ^2 ≤ 269/24000) (hc : 31 ≤ ρ * c) :
    FiniteMatrixWeakGap U lam ((c * δ)^2) := by
  intro X hX
  have ht := mixed_gap U he h X hX
  have hE := matrixCoordinateEnergy_nonneg U X
  have hy := sq_nonneg (ρ * Real.sqrt (matrixCoordinateEnergy U X) - c * δ)
  rw [sub_sq, mul_pow, Real.sq_sqrt hE] at hy
  have ha := mul_le_mul_of_nonneg_right hl hE
  have hb := mul_le_mul_of_nonneg_right hc
    (mul_nonneg he (Real.sqrt_nonneg (matrixCoordinateEnergy U X)))
  linarith only [ht, hy, ha, hb]

/-- Convenient power of two gap with root tolerance 1024δ. -/
theorem shear_weak_gap (U : Fin 6 → UnitaryMatrix d) {δ : ℝ}
    (he : 0 ≤ δ) (h : UnsignedLaws U δ) :
    FiniteMatrixWeakGap U (1/128) ((2^10 * δ)^2) :=
  shear_weak_gap_of_params U he h _ (1/32) _ (by norm_num) (by norm_num)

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

#print axioms mixed_gap
#print axioms shear_weak_gap_of_params
#print axioms shear_weak_gap
#print axioms shear_weak_gap_high
#print axioms shear_weak_gap_low

end MIPStar.Connes.ShearSharp
