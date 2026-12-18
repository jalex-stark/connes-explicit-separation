/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixALTCompressedExpansion.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port, see README.md. -/
module

public import GaoYuZhi.MatrixKit.Extras
public import GaoYuZhi.MatrixALTSelectionExpansion
public import GaoYuZhi.MatrixALTOrthogonalSelection

/-!
# ALT expansion after compression and rounding
-/

@[expose] public section
namespace MIPStar.Connes.AltPort

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d h : Nat} [NeZero h]

theorem matrixALTSelection_compression_expansion (U : Fin h → UnitaryMatrix d)
    {S R P : CMatrix d} (hS : 0 ≤ S) (hR : IsStarProjection R) (hSR : 1 - R ≤ S)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hmin : ∀ q, MatrixALTSelectionCandidate U κ R S q → P.rank ≤ q.rank)
    {y : CMatrix d} (hy : IsStarProjection y) (hrank : y.rank < P.rank) :
    κ / 512 * matrixTraceReal d y -
        3 * matrixTraceReal d ((1 - matrixClosedLowSpectralCut S (κ / 512)) * y) ≤
      matrixCoordinateEnergy U y := by
  let b := matrixClosedLowSpectralCut S (κ / 512)
  let z := matrixHalfProjection (b * y * b)
  have hb : IsStarProjection b := matrixClosedLowSpectralCut_isStarProjection S (κ / 512)
  have hz : IsStarProjection z := matrixHalfProjection_isStarProjection _
  have hzb : z ≤ b := matrixHalfProjection_compression_le hb hy
  have hzr : z.rank < P.rank := (matrixHalfProjection_compression_rank_le hb hy).trans_lt hrank
  have he := matrixALTSelection_minimal_rank_expansion U hS hR hSR hκ1 hmin hz hzb hzr
  have hd := matrixHalfProjection_compression_distance_le d hb hy
  have ht := matrixHalfProjection_compression_trace_ge d hb hy
  have hp := matrixIntertwiningEnergy_perturb_le d U U z y
  simp only [matrixIntertwiningEnergy_eq_coordinate, rectHSNorm_sub_comm d z y] at hp
  have hm := mul_le_mul_of_nonneg_left ht (div_nonneg hκ (by norm_num : (0 : ℝ) ≤ 256))
  have hl := matrixTraceReal_projection_product_nonneg d hb.one_sub hy
  have hκl := mul_le_mul_of_nonneg_right hκ1 hl
  change rectHSNorm d (y - z) ^ 2 ≤ _ at hd
  change κ / 256 * (matrixTraceReal d y - 2 * matrixTraceReal d ((1 - b) * y)) ≤
    κ / 256 * matrixTraceReal d z at hm
  change κ / 512 * matrixTraceReal d y - 3 * matrixTraceReal d ((1 - b) * y) ≤ _
  nlinarith only [he, hd, hp, hm, hl, hκl]

end MIPStar.Connes.AltPort
