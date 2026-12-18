module

public import Connes.Refine.Variance

/-!
# A spectral estimate for weighted loss after a channel

For a unital positive trace-preserving J, write S = 1_[r,∞)(D)
and X = (D-r)₊. At the i-th eigenvalue x of D, use

    max(x-r,0)² (1-S) ≤ D² − 2x D + x² I.

Apply J, take the i-th diagonal entry, and sum. This bounds the loss
τ(X² J(1-S)) by twice the variance at D. In particular a small gap in
the spectrum of D is harmless. No smoothing of the sharp cut is needed
on the right side of the estimate.
-/

@[expose] public section
namespace MIPStar.Connes.Refine

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d : ℕ} {A B X Y D : CMatrix d} {s : ℝ}

private theorem diagonal_mono (V : UnitaryMatrix d) (i : Fin d) (h : A ≤ B) :
    (matrixUnitaryConjugation V A i i).re ≤ (matrixUnitaryConjugation V B i i).re := by
  have hh : matrixUnitaryConjugation V A ≤ matrixUnitaryConjugation V B :=
    star_right_conjugate_le_conjugate h V.val
  have hd := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hh)).diag_nonneg (i := i)
  simpa only [Matrix.sub_apply, Complex.sub_re, sub_nonneg] using (Complex.nonneg_iff.mp hd).1

private theorem diagonal_row (V : UnitaryMatrix d) (i : Fin d) (c x : ℝ)
    (h : c • Y ≤ A - (2*x) • B + x^2 • (1 : CMatrix d)) :
    c * (matrixUnitaryConjugation V Y i i).re ≤ (matrixUnitaryConjugation V A i i).re -
       2 * (x * (matrixUnitaryConjugation V B i i).re) + x^2 := by
  have hd := diagonal_mono V i h
  rw [← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul,
    map_add, map_sub, map_smul, map_smul, map_smul, matrixUnitaryConjugation_one] at hd
  simpa only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, mul_one, zero_mul, sub_zero, mul_assoc] using hd

private theorem diagonal_pair (hD : D.IsHermitian) (f : ℝ → ℝ) (Y : CMatrix d) :
    (normalizedTrace (cfc f D * Y)).re =
      (∑ i, f (hD.eigenvalues i) * (matrixUnitaryConjugation hD.eigenvectorUnitary⁻¹ Y i i).re) / d := by
  rw [← matrixUnitaryConjugation_trace hD.eigenvectorUnitary⁻¹, matrixUnitaryConjugation_mul,
    matrix_cfc_conjugate hD, matrixUnitaryConjugation_inv, normalizedTrace_diagonal_mul_real]

theorem diagonal_bound (hD : D.IsHermitian) (f : ℝ → ℝ)
    (h : ∀ x : ℝ, f x • Y ≤ A - (2*x) • B + x^2 • (1 : CMatrix d)) :
    (normalizedTrace (cfc f D * Y)).re ≤
      (normalizedTrace A).re - 2 * (normalizedTrace (D * B)).re + (normalizedTrace (D * D)).re := by
  let V := hD.eigenvectorUnitary⁻¹
  have ha : (normalizedTrace A).re = (∑ i, (matrixUnitaryConjugation V A i i).re) / d := by
    rw [← matrixUnitaryConjugation_trace V]
    simp only [normalizedTrace_re, Matrix.trace, Matrix.diag, Complex.re_sum]
  have hi := diagonal_pair hD (fun x : ℝ => x) B
  rw [cfc_id' ℝ D hD.isSelfAdjoint] at hi
  have hsq := matrix_cfc_trace hD (fun x => x^2)
  rw [cfc_pow (fun x : ℝ => x) 2 D continuous_id.continuousOn, cfc_id' ℝ D hD.isSelfAdjoint,
    sq D] at hsq
  rw [diagonal_pair hD, ha, hi, hsq, ← mul_div_assoc, ← sub_div, ← add_div,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => diagonal_row V i _ (hD.eigenvalues i) (h _)) (Nat.cast_nonneg d)

private theorem pointwise (s x y : ℝ) :
    (max (x - s) 0)^2 * (1 - spectralStep s y) ≤ y * y - (2*x) * y + x^2 := by
  by_cases hs : s ≤ y
  · rw [spectralStep, ite_eq_left hs]
    nlinarith only [sq_nonneg (x-y)]
  rw [spectralStep, ite_eq_right hs, sub_zero, mul_one]
  by_cases hx : s ≤ x
  · rw [max_eq_left (sub_nonneg.mpr hx)]
    nlinarith only [sq_le_sq₀ (sub_nonneg.mpr hx)
      (sub_nonneg.mpr ((le_of_not_ge hs).trans hx)) |>.mpr (sub_le_sub_left (le_of_not_ge hs) x)]
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))]
  nlinarith only [sq_nonneg (x-y)]

theorem square_majorant (hD : D.IsHermitian) (s x : ℝ) :
    (max (x-s) 0)^2 • (1 - matrixSpectralCut D s) ≤ D*D - (2*x) • D + x^2 • (1 : CMatrix d) := by
  have hd : cfc (fun r : ℝ => r) D = D := cfc_id' ℝ D hD.isSelfAdjoint
  have h := cfc_mono (a := D) (fun y _ => pointwise s x y)
    (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _)
  rw [cfc_const_mul _ _ D (D.finite_real_spectrum.continuousOn _),
    cfc_sub _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _),
    cfc_const (1 : ℝ) D hD.isSelfAdjoint, map_one,
    cfc_add D _ _ (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _),
    cfc_sub _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _),
    cfc_mul (fun r : ℝ => r) (fun r => r) D continuous_id.continuousOn continuous_id.continuousOn,
    cfc_const_mul _ _ D (D.finite_real_spectrum.continuousOn _), hd,
    cfc_const (x^2) D hD.isSelfAdjoint, Algebra.algebraMap_eq_smul_one] at h
  exact h

end MIPStar.Connes.Refine
