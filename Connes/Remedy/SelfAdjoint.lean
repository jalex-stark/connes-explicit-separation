module

public import Connes.MatrixSupport.Variation
public import Connes.MatrixSupport.Spectral
public import Connes.Remedy.Median
public import Connes.GyzInterface

/-! Spectral reduction for positive half-rank inequalities.
Adapted from Gao–Yu–Zhi, ThomGame Analysis, MatrixCheegerSelfAdjoint
revision 714041680d5a7125d0f475d63241e433fce65713. -/

@[expose] public section
namespace MIPStar.Connes.Remedy
open MIPStar.Connes.MatrixSupport

open AltPort Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d h : ℕ}

theorem diagonal_rank (V : UnitaryMatrix d) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (matrixUnitaryConjugation V (diagonal fun i => (p i : ℂ))).rank ≤
      (Finset.univ.filter fun i => 0 < p i).card := by
  classical
  rw [matrixUnitaryConjugation_apply]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  exact Finset.card_le_card fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (hp i)
      (fun he => (Finset.mem_filter.mp hi).2 (by rw [←he, Complex.ofReal_zero]))⟩

variable [NeZero d]

theorem selfadjoint (U : Fin h → UnitaryMatrix d)
    {g : ℝ} (hg : 0 ≤ g)
    (ht : ∀ p : CMatrix d, 0 ≤ p → 2 * p.rank ≤ d →
      g * hsNorm p ^ 2 ≤ matrixCoordinateEnergy U p)
    {X : CMatrix d} (hX : Matrix.IsHermitian X) :
    g * hsNorm (X - ((normalizedTrace X).re : ℂ) • 1) ^ 2 ≤ matrixCoordinateEnergy U X := by
  let V := hX.eigenvectorUnitary
  let W := matrixEigenbasisTuple hX U
  have hl (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
      (hr : 2 * (Finset.univ.filter fun i => 0 < p i).card ≤ Fintype.card (Fin d)) :
      g * (1 / (d : ℝ) * ∑ i, p i ^ 2) ≤ finiteWeightedEnergy (matrixEnergyWeight W) p := by
    rw [Fintype.card_fin] at hr
    have hd : 0 ≤ (diagonal (fun i => (p i : ℂ))) :=
      Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.diagonal (fun i => by
        change (0:ℂ) ≤ (p i : ℂ)
        exact_mod_cast hp i))
    have hh := ht _ (star_right_conjugate_nonneg hd V.val)
      ((Nat.mul_le_mul_left _ (diagonal_rank V p hp)).trans hr)
    change g * hsNorm (matrixUnitaryConjugation V _)^2 ≤
      matrixCoordinateEnergy U (matrixUnitaryConjugation V _) at hh
    rw [matrixUnitaryConjugation_hsNorm,hsNorm_diagonal_real_sq,
      matrixCoordinateEnergy_conjugate_diagonal] at hh
    rw [one_div,inv_mul_eq_div]
    exact hh
  have hh := median (matrixEnergyWeight W) (matrixEnergyWeight_nonneg W)
    hg (by positivity : (0:ℝ) ≤ 1 / d) hl hX.eigenvalues
  rw [hsNorm_selfAdjoint_center_spectral hX, normalizedTrace_eq_eigenvalue_sum hX,
    matrixCoordinateEnergy_spectral hX]
  simpa only [Fintype.card_fin, one_div, div_eq_mul_inv, mul_comm _ ((d : ℝ)⁻¹),
    finiteWeightedEnergy, W, mul_one] using hh

end MIPStar.Connes.Remedy
