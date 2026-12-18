module

public import Connes.SmoothCover.Integrate
public import Connes.GyzInterface

/-!
# The complete energy inequality

Adapt the doubling, prepending and finite reindexing arguments from GYZ
MatrixResolventUnitaryBound and MatrixResolventFamilyEnergy (revision in
ThomGame.Analysis). Both halves of the doubled commutator now have equal norm, so
there is no further factor of two.
-/

@[expose] public section
namespace MIPStar.Connes.SmoothCover

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d h : ℕ} [NeZero d] {lam : ℝ}

theorem unitary_bound (hl : 0 < lam) (F : ℕ → CMatrix d) (hf : ∀ i, IsStarProjection (F i))
    (u : UnitaryMatrix d) (n : ℕ) :
    (∑ i ∈ Finset.range n, hsNorm (u.val * matrixResolventDifferenceFamily lam 0 F i -
      matrixResolventDifferenceFamily lam 0 F i * u.val)^2) ≤
      (40 / lam) * ∑ i ∈ Finset.range n, hsNorm (u.val*F i-F i*u.val)^2 := by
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
  simp_rw [e, matrixUnitaryDouble_commutator_hsNorm_sq] at h
  exact h

theorem initial_bound {P : CMatrix d} (hl : 0 < lam) (hp : IsStarProjection P)
    (F : ℕ → CMatrix d) (hf : ∀ i, IsStarProjection (F i))
    (u : UnitaryMatrix d) (n : ℕ) :
    (∑ i ∈ Finset.range n, hsNorm (u.val * matrixResolventDifferenceFamily lam P F i -
      matrixResolventDifferenceFamily lam P F i * u.val)^2) ≤
      (40 / lam) * (hsNorm (u.val*P-P*u.val)^2 +
        ∑ i ∈ Finset.range n, hsNorm (u.val*F i-F i*u.val)^2) := by
  have g (i : ℕ) : IsStarProjection (matrixProjectionPrepend P F i) := by
    cases i with
    | zero => exact hp
    | succ i => exact hf i
  have h := unitary_bound hl (matrixProjectionPrepend P F) g u (n+1)
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
  simp only [matrixResolventDifferenceFamily, matrixProjectionPrepend_partial_sum,
    matrixProjectionPrepend, matrixProjectionPartialSum_zero] at h
  rw [add_comm (∑ i ∈ Finset.range n, hsNorm (u.val*F i-F i*u.val)^2)] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans h

theorem energy_bound {P : CMatrix d} (hl : 0 < lam) (hp : IsStarProjection P)
    (F : ℕ → CMatrix d) (hf : ∀ i, IsStarProjection (F i))
    (U : Fin h → UnitaryMatrix d) (n : ℕ) :
    (∑ i : Fin n, matrixCoordinateEnergy U (matrixResolventDifferenceFamily lam P F i)) ≤
      (40 / lam) * (matrixCoordinateEnergy U P +
        ∑ i ∈ Finset.range n, matrixCoordinateEnergy U (F i)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => matrixCoordinateEnergy U
    (matrixResolventDifferenceFamily lam P F i))]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => initial_bound hl hp F hf (U j) n)
  have hw := mul_le_mul_of_nonneg_left hs (lazyMarkovWeight_nonneg h)
  unfold matrixCoordinateEnergy
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hw ⊢
  rw [Finset.sum_comm] at hw
  have he : (∑ j : Fin h, ∑ i ∈ Finset.range n, hsNorm ((U j).val * F i - F i * (U j).val) ^ 2) =
      ∑ i ∈ Finset.range n, ∑ j : Fin h, hsNorm ((U j).val * F i - F i * (U j).val) ^ 2 :=
    Finset.sum_comm
  rw [he] at hw
  convert hw using 1
  ring

end MIPStar.Connes.SmoothCover
