module

public import Connes.SmoothCover.Raw
public import Connes.GyzInterface

/-!
# Spectral estimates on one effect

The high cut includes the endpoint. Each inequality follows by the real
functional calculus on the entire (finite) spectrum.
-/

@[expose] public section
namespace MIPStar.Connes.SmoothCover

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d : ℕ} {A : CMatrix d} {s : ℝ}

/-- Lower bound on the high spectral subspace. -/
theorem cut_inside (hA : 0 ≤ A) (s : ℝ) :
    s • matrixSpectralCut A s ≤ A * matrixSpectralCut A s := by
  have hh := hA.isSelfAdjoint
  have hid : cfc (fun t : ℝ => t) A = A := cfc_id' ℝ A hh
  conv_rhs => lhs; rw [← hid]
  rw [matrixSpectralCut, ← cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _),
    ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  apply cfc_mono _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
  intro t _
  by_cases ht : s ≤ t <;> simp [spectralStep, ht]

/-- Upper bound on the complementary low spectral subspace. -/
theorem cut_outside (hA : 0 ≤ A) (s : ℝ) :
    (1 - matrixSpectralCut A s) * A ≤ s • (1 - matrixSpectralCut A s) := by
  have hh := hA.isSelfAdjoint
  have hid : cfc (fun t : ℝ => t) A = A := cfc_id' ℝ A hh
  have he : cfc (fun t : ℝ => 1 - spectralStep s t) A = 1 - matrixSpectralCut A s := by
    rw [cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
      cfc_const (1 : ℝ) A hh, map_one]
    rfl
  rw [← he]
  conv_lhs => rhs; rw [← hid]
  rw [← cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _),
    ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  apply cfc_mono _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
  intro t _
  by_cases ht : s ≤ t
  · simp [spectralStep, ht]
  · simpa only [spectralStep, ite_eq_right ht, sub_zero, one_mul, mul_one] using (lt_of_not_ge ht).le

/-- The positive rounding error is bounded by both the effect and the threshold. -/
theorem cut_rounding (hA : 0 ≤ A) (hA1 : A ≤ 1) (hs : 0 ≤ s) :
    (A - matrixSpectralCut A s)⁺ ≤ A ∧
    (A - matrixSpectralCut A s)⁺ ≤ s • (1 : CMatrix d) := by
  have hh := hA.isSelfAdjoint
  have hid : cfc (fun t : ℝ => t) A = A := cfc_id' ℝ A hh
  have he : cfc (fun _ : ℝ => s) A = s • (1 : CMatrix d) := by
    rw [cfc_const s A hh, Algebra.algebraMap_eq_smul_one]
  rw [matrix_spectral_rounding_posPart_cfc hh.isHermitian]
  constructor
  · refine le_trans ?_ hid.le
    apply cfc_mono _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
    intro t ht
    exact max_le (sub_le_self _ (spectralStep_nonneg s t)) (spectrum_nonneg_of_nonneg hA ht)
  · rw [← he]
    apply cfc_mono _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
    intro t ht
    exact (real_spectral_rounding_posPart_le_rank_weight hs (spectrum_nonneg_of_nonneg hA ht)
      ((CFC.le_one_iff (R := ℝ) A hh).mp hA1 _ ht)).trans (by split_ifs <;> simp [hs])

/-- A strictly positive threshold cannot introduce any new support. -/
theorem cut_support (A : CMatrix d) (hs : 0 < s) :
    matrixSpectralCut A s ≤ matrixRealSupport A := by
  unfold matrixSpectralCut matrixRealSupport
  apply cfc_mono _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
  intro x _
  by_cases hz : x = 0
  · subst x
    simp [spectralStep, hs.not_ge]
  · simp only [ite_eq_right hz]
    unfold spectralStep
    split_ifs <;> norm_num

end MIPStar.Connes.SmoothCover
