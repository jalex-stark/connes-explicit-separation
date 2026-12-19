import Connes.Phase3Obstruction.Falling

/-!
Apply the weighted estimate in the eigenbasis, using the same
change of basis as Weighted/MatrixWindow. The threshold may now
lie far from the center, so we re-estimate the rounding error on
the larger interval via the diagonal projection identity. Compare
AltPort/MatrixSpectralRounding (Gao–Yu–Zhi).
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Finset MeasureTheory
open Set (Icc)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
variable {d h : ℕ} {X P : CMatrix d} {r s a u : ℝ} {w : ℝ → ℝ}

theorem wideScalar {t x b : ℝ} (ht : 1/100 ≤ t) (hu : t ≤ 99/100)
    (hb : 0 ≤ b ∧ b ≤ 1) :
    mismatch (spectralStep t x) b ≤ 10000 * mismatch x b := by
  have hp := sub_nonneg.mpr hb.2
  have e : spectralStep t x^2 ≤ 10000*x^2 ∧
      (1-spectralStep t x)^2 ≤ 10000*(1-x)^2 := by
    unfold spectralStep
    by_cases k : t ≤ x
    · rw [if_pos k]
      constructor <;> nlinarith only [ht.trans k,sq_nonneg (1-x)]
    · rw [if_neg k]
      constructor <;> nlinarith only [(le_of_not_ge k).trans hu,sq_nonneg x]
  unfold mismatch
  linarith only [mul_le_mul_of_nonneg_right e.1 hp,mul_le_mul_of_nonneg_right e.2 hb.1]

theorem wideDistance (hx : Matrix.IsHermitian X) (hp : IsStarProjection P) {t : ℝ}
    (ht : 1/100 ≤ t) (hu : t ≤ 99/100) :
    hsNorm (matrixSpectralCut X t - P) ≤ 100 * hsNorm (X-P) := by
  let V : UnitaryMatrix d := hx.eigenvectorUnitary
  let Q := matrixUnitaryConjugation V⁻¹ P
  have hq : IsStarProjection Q := mapStarProjection hp (Unitary.conjStarAlgAut ℂ (CMatrix d) V⁻¹)
  have e : matrixUnitaryConjugation V⁻¹ X =
      Matrix.diagonal (fun i => (hx.eigenvalues i : ℂ)) := hx.conjStarAlgAut_star_eigenvectorUnitary
  have f : matrixUnitaryConjugation V⁻¹ (matrixSpectralCut X t) =
      Matrix.diagonal (fun i => (spectralStep t (hx.eigenvalues i) : ℂ)) := by
    rw [matrixSpectralCut, matrix_cfc_conjugate hx]
    exact matrixUnitaryConjugation_inv V _
  apply (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg (by norm_num) (hsNorm_nonneg _))).mp
  rw [← matrixUnitaryConjugation_hsNorm V⁻¹ (X-P),
      ← matrixUnitaryConjugation_hsNorm V⁻¹ (matrixSpectralCut X t - P),map_sub,map_sub,e,f,mul_pow,
      show (100:ℝ)^2 = 10000 by norm_num,hsNorm_diagonal_sub_projection_sq _ hq,
      hsNorm_diagonal_sub_projection_sq _ hq,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  exact sum_le_sum fun i _ => wideScalar ht hu (matrixProjection_diagonal_bounds hq i)

variable [NeZero h]

theorem wideIntegral (hx : Matrix.IsHermitian X) (hp : IsStarProjection P)
    (U : Fin h → UnitaryMatrix d)
    (hw : Continuous w) (hl : ∀ t ∈ Icc a u, w t ≤ t ∧ w t ≤ 1-t) (ha : a ≤ u) :
    (∫ t in a..u, w t * matrixCoordinateEnergy U (matrixSpectralCut X t)) ≤
      Real.sqrt (hsNorm (X-P)^2/4 * matrixCoordinateEnergy U X) + matrixCoordinateEnergy U X := by
  obtain ⟨b,hb,hq⟩ := mismatch_eq hx hp
  have l := fallingIntegral (fun p : Fin d × Fin d =>
    matrixEnergyWeight (matrixEigenbasisTuple hx U) p.1 p.2)
    (fun p => hx.eigenvalues p.1) (fun p => hx.eigenvalues p.2) (fun p => b p.1)
    (fun p => matrixEnergyWeight_nonneg _ _ _) (fun p => hb p.1) hw hl ha
  simp only [Fintype.sum_prod_type, ← matrixSpectralCut_energy hx,
    ← matrixCoordinateEnergy_spectral hx] at l
  rw [mismatch_sum (matrixEigenbasisTuple hx U) (fun i => mismatch (hx.eigenvalues i) (b i)),hq] at l
  exact l

#print axioms wideIntegral
#print axioms wideDistance
end MIPStar.Connes.Phase3Obstruction
