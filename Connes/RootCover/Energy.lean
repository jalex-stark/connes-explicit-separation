module

public import Connes.RootCover.Test

@[expose] public section
/-!
# Square-root energy of successive resolvent increments

Use the same integration and diagonal doubling as SmoothCover. The
integrated column inequality is the checked ThomGame.Analysis of Gao–Yu–Zhi
MatrixResolventIntegratedBound (revision recorded in ThomGame.Analysis).
-/

namespace MIPStar.Connes.RootCover

open ThomGame.Analysis MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} [NeZero d] {lam : ℝ} {S F U : CMatrix d}

theorem step_bound (hl : 0 < lam) (hs : 0 ≤ S) (hf : IsStarProjection F)
    (hu : IsSelfAdjoint U) :
    hsNorm (U * CFC.sqrt (matrixProjectionResolventDifference lam S F) -
      CFC.sqrt (matrixProjectionResolventDifference lam S F) * U) ^ 2 ≤
      4 * lam * (∫ t in (0 : ℝ)..1, matrixResolventColumnEnergy lam S F U t) +
        (4 / lam) * hsNorm (U*F-F*U)^2 := by
  obtain ⟨E,he,h⟩ := test_root (matrixProjectionResolventDifference_nonneg hl hs hf) hu
  apply (h.trans (SmoothCover.integrate_test hl hs hf hu he)).trans_eq
  have k : lam * (4 * lam⁻¹^2 * hsNorm (U*F-F*U)^2) =
      (4/lam) * hsNorm (U*F-F*U)^2 := by field_simp
  rw [mul_add,k]
  ring

theorem symmetry_bound (hl : 0 < lam) (F : ℕ → CMatrix d) (hf : ∀ i, IsStarProjection (F i))
    (hu : IsSelfAdjoint U) (huu : U * U = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, hsNorm (U * CFC.sqrt (matrixResolventDifferenceFamily lam 0 F i) -
      CFC.sqrt (matrixResolventDifferenceFamily lam 0 F i) * U)^2) ≤
      (20 / lam) * ∑ i ∈ Finset.range n, hsNorm (U*F i-F i*U)^2 := by
  have h := matrixResolvent_integrated_family hl F hf U hu huu n
  have p := Finset.sum_le_sum (s := Finset.range n) (fun i _ =>
    step_bound hl (matrixProjectionPartialSum_nonneg (le_refl 0) F hf i) (hf i) hu)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at p
  apply p.trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 4*lam)) _).trans
  apply le_of_eq
  rw [← mul_assoc, ← add_mul]
  congr 1
  field_simp
  ring

omit [NeZero d] in
theorem double {Y : CMatrix d} (hy : 0 ≤ Y) :
    CFC.sqrt (matrixDiagonalDouble d Y) = matrixDiagonalDouble d (CFC.sqrt Y) := by
  apply CFC.sqrt_unique _ (matrixDiagonalDouble_nonneg d (CFC.sqrt_nonneg _))
  rw [←map_mul,CFC.sqrt_mul_sqrt_self _ hy]

theorem unitary_bound (hl : 0 < lam) (F : ℕ → CMatrix d) (hf : ∀ i, IsStarProjection (F i))
    (u : UnitaryMatrix d) (n : ℕ) :
    (∑ i ∈ Finset.range n, hsNorm (u.val * CFC.sqrt (matrixResolventDifferenceFamily lam 0 F i) -
      CFC.sqrt (matrixResolventDifferenceFamily lam 0 F i) * u.val)^2) ≤
      (20 / lam) * ∑ i ∈ Finset.range n, hsNorm (u.val*F i-F i*u.val)^2 := by
  have h := symmetry_bound hl (fun i => matrixDiagonalDouble d (F i))
    (fun i => matrixDiagonalDouble_projection d (hf i))
    (matrixUnitaryDouble_isSelfAdjoint u) (matrixUnitaryDouble_mul_self u) n
  have e (i : ℕ) : matrixResolventDifferenceFamily lam 0 (fun i => matrixDiagonalDouble d (F i)) i =
      matrixDiagonalDouble d (matrixResolventDifferenceFamily lam 0 F i) := by
    have hs := matrixProjectionPartialSum_nonneg (le_refl 0) F hf i
    unfold matrixResolventDifferenceFamily matrixProjectionResolventDifference
    rw [matrixDiagonalDouble_partial_sum, ← map_add, map_smul, map_sub,
      matrixDiagonalDouble_resolvent d hl hs,
      matrixDiagonalDouble_resolvent d hl (add_nonneg hs (hf i).nonneg)]
  have hd (i : ℕ) := double (matrixResolventDifferenceFamily_nonneg hl
    (le_refl (0 : CMatrix d)) F hf i)
  simp_rw [e,hd,matrixUnitaryDouble_commutator_hsNorm_sq] at h
  exact h

theorem energy_bound (hl : 0 < lam)
    (F : ℕ → CMatrix d) (hf : ∀ i, IsStarProjection (F i))
    (U : Fin h → UnitaryMatrix d) (n : ℕ) :
    (∑ i : Fin n, matrixCoordinateEnergy U (CFC.sqrt (matrixResolventDifferenceFamily lam 0 F i))) ≤
      (20 / lam) * (∑ i ∈ Finset.range n, matrixCoordinateEnergy U (F i)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => matrixCoordinateEnergy U
    (CFC.sqrt (matrixResolventDifferenceFamily lam 0 F i)))]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => unitary_bound hl F hf (U j) n)
  have hw := mul_le_mul_of_nonneg_left hs (lazyMarkovWeight_nonneg h)
  unfold matrixCoordinateEnergy
  simp only [← Finset.mul_sum] at hw ⊢
  rw [Finset.sum_comm] at hw
  have he : (∑ j : Fin h, ∑ i ∈ Finset.range n, hsNorm ((U j).val * F i - F i * (U j).val) ^ 2) =
      ∑ i ∈ Finset.range n, ∑ j : Fin h, hsNorm ((U j).val * F i - F i * (U j).val) ^ 2 :=
    Finset.sum_comm
  rw [he] at hw
  convert hw using 1
  ring

end
end MIPStar.Connes.RootCover
