module

public import Connes.MatrixSupport.Spectral
public import Connes.GyzInterface

/-!
# Projection displacement at an upper-half threshold

Adapted from Gao–Yu–Zhi, ThomGame/Analysis/MatrixSpectralRounding.lean
at 714041680d5a7125d0f475d63241e433fce65713, via AltPort. As in Pulse restrict
the cut to the upper half. For the first correction only we use the smaller
window [1/2,9/16], so the displacement factor drops to 16/7.
-/

@[expose] public section
namespace MIPStar.Connes.ProbeWindow
open MIPStar.Connes.MatrixSupport

open AltPort Set
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem step_le (x b s : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hs : s ∈ Icc (1 / 2 : ℝ) (9 / 16)) :
    spectralStep s x ^ 2 * (1 - b) + (1 - spectralStep s x) ^ 2 * b ≤
      (16/7)^2 * (x ^ 2 * (1 - b) + (1 - x) ^ 2 * b) := by
  by_cases hx : s ≤ x
  · have hx₀ : 1 / 2 ≤ x := hs.1.trans hx
    have hx₂ : 0 ≤ (16/7)^2 * x ^ 2 - 1 := by nlinarith
    have h₁ := mul_nonneg hx₂ (sub_nonneg.mpr hb₁)
    have h₂ := mul_nonneg (sq_nonneg (1 - x)) hb₀
    simp only [spectralStep, if_pos hx, one_pow, sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_mul, add_zero, one_mul]
    nlinarith
  · have hx₁ : x ≤ 9 / 16 := (le_of_not_ge hx).trans hs.2
    have hx₂ : 0 ≤ (16/7)^2 * (1 - x) ^ 2 - 1 := by nlinarith
    have h₁ := mul_nonneg hx₂ hb₀
    have h₂ := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hb₁)
    simp only [spectralStep, if_neg hx, zero_pow (by decide : 2 ≠ 0),
      zero_mul, zero_add, sub_zero, one_pow, one_mul]
    nlinarith

variable {d : Nat} {X P : CMatrix d}

theorem diagonal_le (e : Fin d → ℝ)
    (hP : IsStarProjection P) (s : ℝ) (hs : s ∈ Icc (1 / 2 : ℝ) (9 / 16)) :
    hsNorm (Matrix.diagonal (fun i => (spectralStep s (e i) : ℂ)) - P) ^ 2 ≤
      (16/7)^2 * hsNorm (Matrix.diagonal (fun i => (e i : ℂ)) - P) ^ 2 := by
  rw [hsNorm_diagonal_sub_projection_sq _ hP, hsNorm_diagonal_sub_projection_sq _ hP,
    ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  exact Finset.sum_le_sum fun i _ => step_le (e i) (P i i).re s
    (matrixProjection_diagonal_bounds hP i).1 (matrixProjection_diagonal_bounds hP i).2 hs

theorem round_le (hX : Matrix.IsHermitian X) (hP : IsStarProjection P)
    (s : ℝ) (hs : s ∈ Icc (1 / 2 : ℝ) (9 / 16)) :
    hsNorm (matrixSpectralCut X s - P) ^ 2 ≤ (16/7)^2 * hsNorm (X - P) ^ 2 := by
  let V : UnitaryMatrix d := hX.eigenvectorUnitary
  let Q : CMatrix d := matrixUnitaryConjugation V⁻¹ P
  have hQ : IsStarProjection Q := mapStarProjection hP (Unitary.conjStarAlgAut ℂ (CMatrix d) V⁻¹)
  have heX : matrixUnitaryConjugation V⁻¹ X = Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) :=
    hX.conjStarAlgAut_star_eigenvectorUnitary
  have heS : matrixUnitaryConjugation V⁻¹ (matrixSpectralCut X s) =
      Matrix.diagonal (fun i => (spectralStep s (hX.eigenvalues i) : ℂ)) := by
    rw [matrixSpectralCut_eq_conjugate hX]
    exact matrixUnitaryConjugation_inv V _
  have hleft : hsNorm (matrixSpectralCut X s - P) =
      hsNorm (Matrix.diagonal (fun i => (spectralStep s (hX.eigenvalues i) : ℂ)) - Q) := by
    rw [← matrixUnitaryConjugation_hsNorm V⁻¹ (matrixSpectralCut X s - P), map_sub, heS]
  have hright : hsNorm (X - P) = hsNorm (Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) - Q) := by
    rw [← matrixUnitaryConjugation_hsNorm V⁻¹ (X - P), map_sub, heX]
  rw [hleft, hright]
  exact diagonal_le _ hQ s hs

end MIPStar.Connes.ProbeWindow
