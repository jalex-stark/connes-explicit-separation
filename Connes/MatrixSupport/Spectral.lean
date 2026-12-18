module

public import Connes.MatrixSupport.Variation

/-!
# Energy in an eigenbasis

The public MatrixKit diagonal formula gives both the scalar reduction and the
functional-calculus contraction used by Double. The interface names agree with Gao,
Yu and Zhi's MatrixCheegerSelfAdjoint, MatrixSpectralCut and MatrixFunctionalCalculusEnergy.
-/

@[expose] public section
namespace MIPStar.Connes.MatrixSupport

open AltPort Matrix Finset
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d h : ℕ} {X : CMatrix d}

theorem hsNorm_diagonal_real_sq (a : Fin d → ℝ) :
    hsNorm (diagonal fun i => (a i : ℂ)) ^ 2 = (∑ i, a i ^ 2) / d := by
  simp [hsNorm_sq, diagonal_apply, apply_ite, Real.norm_eq_abs]

theorem hsNorm_selfAdjoint_center_spectral (hX : X.IsHermitian) (c : ℝ) :
    hsNorm (X - (c : ℂ) • 1) ^ 2 = (∑ i, (hX.eigenvalues i - c) ^ 2) / d := by
  let V := hX.eigenvectorUnitary
  let A := diagonal fun i => (hX.eigenvalues i : ℂ)
  have ha : matrixUnitaryConjugation V A = X := hX.spectral_theorem.symm
  have eq : diagonal (fun i => ((hX.eigenvalues i - c : ℝ) : ℂ)) = A - (c : ℂ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [A, h]
  have e := hsNorm_diagonal_real_sq (fun i => hX.eigenvalues i - c)
  rw [eq, ← matrixUnitaryConjugation_hsNorm V, map_sub, ha, map_smul,
    matrixUnitaryConjugation_one] at e
  exact e

theorem matrixCoordinateEnergy_conjugate_diagonal (V : UnitaryMatrix d)
    (U : Fin h → UnitaryMatrix d) (a : Fin d → ℝ) :
    matrixCoordinateEnergy U (matrixUnitaryConjugation V (diagonal fun i => (a i : ℂ))) =
      finiteWeightedEnergy (matrixEnergyWeight (fun j => V⁻¹ * U j * V)) a := by
  have e := matrixCoordinateEnergy_conjugate V (fun j => V⁻¹ * U j * V)
    (diagonal fun i => (a i : ℂ))
  rw [matrixCoordinateEnergy_diagonal] at e
  simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using e

theorem matrixBasisProjection_eq_cut_diagonal (V : UnitaryMatrix d) (S : Finset (Fin d)) :
    matrixBasisProjection V S = matrixUnitaryConjugation V
      (diagonal fun i => (finiteCutVector S i : ℂ)) := by
  simp [matrixBasisProjection, finiteCutVector, apply_ite]

theorem matrixBasisProjection_singleton_orthogonal (U : UnitaryMatrix d) {i j : Fin d}
    (hij : i ≠ j) : matrixBasisProjection U {i} * matrixBasisProjection U {j} = 0 := by
  rw [matrixBasisProjection_eq_cut_diagonal, matrixBasisProjection_eq_cut_diagonal,
    ← matrixUnitaryConjugation_mul, diagonal_mul_diagonal]
  have e : (fun k => (finiteCutVector {i} k : ℂ) * (finiteCutVector {j} k : ℂ)) = 0 := by
    funext k
    by_cases hk : k = i
    · subst k; simp [finiteCutVector, hij]
    · simp [finiteCutVector, hk]
  simp only [e, diagonal_zero', map_zero]

theorem matrixSpectralCut_eq_conjugate (hX : X.IsHermitian) (s : ℝ) :
    matrixSpectralCut X s = matrixUnitaryConjugation hX.eigenvectorUnitary
      (diagonal fun i => (spectralStep s (hX.eigenvalues i) : ℂ)) :=
  matrix_cfc_conjugate hX (spectralStep s)

theorem matrixCoordinateEnergy_cfc (hX : X.IsHermitian)
    (U : Fin h → UnitaryMatrix d) (f : ℝ → ℝ) :
    matrixCoordinateEnergy U (cfc f X) =
      ∑ i, ∑ j, matrixEnergyWeight (matrixEigenbasisTuple hX U) i j *
        (f (hX.eigenvalues j) - f (hX.eigenvalues i)) ^ 2 := by
  rw [matrix_cfc_conjugate hX, matrixCoordinateEnergy_conjugate_diagonal]
  rfl

/-- Apply the scalar Lipschitz bound separately on each ordered eigenvalue pair. -/
theorem matrixCoordinateEnergy_cfc_le (U : Fin h → UnitaryMatrix d)
    (hA : X.IsHermitian) (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b, |f a - f b| ≤ L * |a - b|) :
    matrixCoordinateEnergy U (cfc f X) ≤ L ^ 2 * matrixCoordinateEnergy U X := by
  rw [matrixCoordinateEnergy_cfc hA, matrixCoordinateEnergy_spectral hA, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm (L^2)]
  apply mul_le_mul_of_nonneg_left _ (matrixEnergyWeight_nonneg _ _ _)
  rw [← sq_abs, ← sq_abs (hA.eigenvalues j - _), ← mul_pow]
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hL (abs_nonneg _))).mpr (hf _ _)

/-- Truncation to the interval from `-K` to `K` when `K ≥ 0`. -/
def realNormClamp (K t : ℝ) : ℝ := max (-K) (min K t)

theorem realNormClamp_norm_le (K : ℝ) (hK : 0 ≤ K) (t : ℝ) : ‖realNormClamp K t‖ ≤ K :=
  (Real.norm_eq_abs _).trans_le (abs_le.mpr
    ⟨le_max_left _ _, max_le (neg_le_self hK) (min_le_left _ _)⟩)

theorem clamp_dist (K x y : ℝ) : |realNormClamp K x - realNormClamp K y| ≤ |x-y| := by
  have hmin : |min K x - min K y| ≤ |x-y| := by
    simpa using abs_min_sub_min_le_max K x K y
  exact (abs_max_sub_max_le_max (-K) _ (-K) _).trans (max_le (by simp) hmin)

theorem matrixCoordinateEnergy_normClamp_le (U : Fin h → UnitaryMatrix d)
    (K : ℝ) (hA : X.IsHermitian) :
    matrixCoordinateEnergy U (cfc (realNormClamp K) X) ≤ matrixCoordinateEnergy U X := by
  simpa using matrixCoordinateEnergy_cfc_le U hA (realNormClamp K) zero_le_one
    (fun x y => by simpa using clamp_dist K x y)

end MIPStar.Connes.MatrixSupport
