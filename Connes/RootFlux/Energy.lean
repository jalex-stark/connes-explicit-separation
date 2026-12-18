module

public import Connes.RootFlux.Step

@[expose] public section
/-! The potential telescopes from the scalar matrix to a nonnegative
terminal value. The unitary argument uses RootCover's diagonal doubling. -/
namespace MIPStar.Connes.RootFlux
open ThomGame.Analysis
open RootCover (double)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} [NeZero d] {lam : ℝ} {S F U : CMatrix d}

theorem symmetry_bound (hl : 0 < lam) (F : ℕ → CMatrix d) (hf : ∀ i, IsStarProjection (F i))
    (hu : IsSelfAdjoint U) (huu : U * U = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, hsNorm (U * CFC.sqrt (matrixResolventDifferenceFamily lam 0 F i) -
      CFC.sqrt (matrixResolventDifferenceFamily lam 0 F i) * U)^2) ≤
      (2 / lam) * ∑ i ∈ Finset.range n, hsNorm (U*F i-F i*U)^2 := by
  have bound (k : ℕ) :
      (∑ i ∈ Finset.range k, hsNorm (U * CFC.sqrt (matrixResolventDifferenceFamily lam 0 F i) -
        CFC.sqrt (matrixResolventDifferenceFamily lam 0 F i) * U)^2) +
        2*matrixResolventPotential (lam • 1+matrixProjectionPartialSum 0 F k) U ≤
      (2 / lam) * ∑ i ∈ Finset.range k, hsNorm (U*F i-F i*U)^2 := by
    induction k with
    | zero => simp [matrixResolventPotential_scalar hl hu huu]
    | succ k ih =>
      have he := step_bound hl (matrixProjectionPartialSum_nonneg (le_refl 0) F hf k)
        (hf k) hu huu
      rw [Finset.sum_range_succ,Finset.sum_range_succ,matrixProjectionPartialSum_succ]
      unfold matrixResolventDifferenceFamily at ih ⊢
      linarith only [ih,he]
  have hp := matrixResolventPotential_nonneg hl
    (matrixProjectionPartialSum_nonneg (le_refl 0) F hf n) hu huu
  linarith only [bound n,hp]

theorem unitary_bound (hl : 0 < lam) (F : ℕ → CMatrix d) (hf : ∀ i, IsStarProjection (F i))
    (u : UnitaryMatrix d) (n : ℕ) :
    (∑ i ∈ Finset.range n, hsNorm (u.val * CFC.sqrt (matrixResolventDifferenceFamily lam 0 F i) -
      CFC.sqrt (matrixResolventDifferenceFamily lam 0 F i) * u.val)^2) ≤
      (2 / lam) * ∑ i ∈ Finset.range n, hsNorm (u.val*F i-F i*u.val)^2 := by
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
      (2 / lam) * (∑ i ∈ Finset.range n, matrixCoordinateEnergy U (F i)) := by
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
end MIPStar.Connes.RootFlux
