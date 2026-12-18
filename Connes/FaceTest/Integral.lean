import Connes.MatrixSupport.Variation
import Connes.MatrixSupport.Spectral
import Connes.Vary.Levels
import Connes.GyzInterface

/-!
# Integrating a signed test on spectral projections

The common scalar formula is the Gao–Yu–Zhi squared-level coarea
bound used in Vary. Here the functional is signed and the level
projections can have arbitrary rank.
-/
namespace MIPStar.Connes.FaceTest
open MIPStar.Connes.MatrixSupport

open AltPort Gauge
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero h] {U : Fin h → UnitaryMatrix d} {Z : CMatrix d}

theorem integrated {K : CMatrix d →ₗ[ℝ] ℝ}
    (hp : ∀ p, IsStarProjection p → K p ≤ matrixCoordinateEnergy U p)
    (hz : IsSelfAdjoint Z) :
    K (Z*Z) ≤ Real.sqrt (matrixCoordinateEnergy U Z * hsNorm Z ^ 2) := by
  let H := hz.isHermitian
  let V := H.eigenvectorUnitary
  let a := H.eigenvalues
  let W := matrixEigenbasisTuple H U
  let w := matrixEnergyWeight W
  let k := fun i => -K (face V i)
  have he : matrixCoordinateEnergy U Z = finiteWeightedEnergy w a :=
    matrixCoordinateEnergy_spectral H U
  have hd : combine V a = Z := diagonal hz
  have hh : hsNorm Z^2 = 1/(d:ℝ) * ∑ i, a i^2 := by
    rw [← square hz,←hd,combine_sq,Vary.trace]
  have hk : K (Z*Z) = -(∑ i, k i * a i^2) := by
    rw [←hd,combine_sq,Vary.functional]
    simp only [k,neg_mul,Finset.sum_neg_distrib,neg_neg]
  have ht (s : ℝ) (_hs : 0 < s) :
      0 * 1 * (∑ i, spectralStep s (a i^2)) ≤
        finiteWeightedEnergy w (fun i => spectralStep s (a i ^ 2)) +
          ∑ i, k i * spectralStep s (a i ^ 2) := by
    have hu := hp (Vary.level Z s) (Vary.level_proj Z s)
    unfold Vary.level at hu
    rw [matrixCoordinateEnergy_cfc H U,cfc_eq hz,Vary.functional] at hu
    simp only [k,neg_mul,Finset.sum_neg_distrib,zero_mul]
    exact sub_nonneg.mpr hu |>.trans_eq (sub_eq_add_neg _ _)
  have h := Vary.variation w a k 0 1 ht
  rw [zero_mul] at h
  rw [he,hh,hk]
  refine (neg_le_iff_add_nonneg.mpr h).trans ?_
  have hr (i : Fin d) : (∑ j, w i j) = (1/(d:ℝ))/4 := by
    haveI : NeZero d := ⟨ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
    rw [matrixEnergyWeight_row_sum]
    ring
  have hc (j : Fin d) : (∑ i, w i j) = (1/(d:ℝ))/4 := by
    haveI : NeZero d := ⟨ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
    rw [matrixEnergyWeight_col_sum]
    ring
  exact Real.le_sqrt_of_sq_le
    (finiteSquareVariation_sq_le w (matrixEnergyWeight_nonneg W) hr hc a)

end MIPStar.Connes.FaceTest
