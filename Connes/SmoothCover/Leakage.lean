module

public import Connes.SmoothCover.Trim

/-!
# Leakage after trimming

Control the angle with the low-energy subspace in operator order, so
the bound holds against every test projection, however small its trace.
-/

@[expose] public section
namespace MIPStar.Connes.SmoothCover

open ThomGame.Analysis Cover
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {A R Q p : CMatrix d} {c u : ℝ}

private theorem gram_add (X Y : CMatrix d) :
    star (X + Y) * (X + Y) ≤ (2 : ℝ) • (star X * X + star Y * Y) := by
  have h : star (X + Y) * (X + Y) + star (X - Y) * (X - Y) =
      (2 : ℝ) • (star X * X + star Y * Y) := by
    rw [two_smul ℝ, star_add, star_sub, add_mul, sub_mul, mul_add, mul_add,
      mul_sub, mul_sub]
    abel
  rw [← h]
  exact le_add_of_nonneg_right (star_mul_self_nonneg _)

private theorem gram_proj (hA : IsStarProjection A) (hR : IsStarProjection R) :
    star (A * R) * (A * R) = R * A * R := by
  rw [StarMul.star_mul, hR.isSelfAdjoint.star_eq, hA.isSelfAdjoint.star_eq,
    ← mul_assoc, mul_assoc R A, hA.isIdempotentElem.eq]

theorem split_projection (hA : IsStarProjection A) (hR : IsStarProjection R)
    (hu : 0 ≤ u) (hb : R * A * R ≤ u • R) :
    A ≤ (2 : ℝ) • (u • (1 : CMatrix d) + (1 - R)) := by
  have he := gram_add (A * R) (A * (1 - R))
  rw [gram_proj hA hR, gram_proj hA hR.one_sub, ← mul_add, show R + (1 - R) = 1 by abel,
      mul_one, hA.isSelfAdjoint.star_eq, hA.isIdempotentElem.eq] at he
  refine he.trans (smul_le_smul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · exact hb.trans (smul_le_smul_of_nonneg_left hR.le_one hu)
  · have hm := star_left_conjugate_le_conjugate hA.le_one (1 - R)
    rw [hR.one_sub.isSelfAdjoint.star_eq, mul_one, hR.one_sub.isIdempotentElem.eq] at hm
    exact hm

theorem angle_transfer (hA : IsStarProjection A) (hR : IsStarProjection R)
    (hu : 0 ≤ u) (hb : R * A * R ≤ u • R)
    (hp : IsStarProjection p) (ht : p * (1 - R) * p ≤ c • p) :
    p * A * p ≤ (2 * (u + c)) • p := by
  have he := star_left_conjugate_le_conjugate (split_projection hA hR hu hb) p
  rw [hp.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    mul_smul_comm, mul_one, smul_mul_assoc, hp.isIdempotentElem.eq] at he
  rw [← smul_smul, add_smul]
  exact he.trans (smul_le_smul_of_nonneg_left (add_le_add le_rfl ht) (by norm_num))

noncomputable def cap : ℝ := (1/2:ℝ)^36

theorem cap_pos : 0 < cap := by norm_num [cap]
theorem cap_lt : cap < 1 := by norm_num [cap]

namespace Route

variable (a : Route U n)

noncomputable abbrev high (i : Fin n) := a.cut (gamma / 2) i

theorem high_proj (i : Fin n) : IsStarProjection (a.high i) :=
  a.cut_proj _ i

theorem difference_rank (i : Fin n) : (a.difference i).rank ≤ (a.F i).rank := by
  have hb := matrixProjectionResolventDifference_rank_le (sq_pos_of_pos gamma_pos)
    (a.state_nonneg i) (a.extended_proj i)
  exact hb.trans (by rw [extended, matrixExtendFiniteFamily_apply])

theorem high_rank (i : Fin n) : (a.high i).rank ≤ (a.F i).rank :=
  (matrixSpectralCut_rank_le (a.difference_nonneg i).isSelfAdjoint.isHermitian
    (half_pos gamma_pos)).trans (a.difference_rank i)

theorem high_leakage (i : Fin n) :
    a.high i * (1 - matrixClosedLowSpectralCut (state a.B a.F i) (kappa / 512)) * a.high i ≤
      (1 / 2 : ℝ) ^ 81 • a.high i := by
  have ht : 0 < kappa / 512 := div_pos kappa_pos (by norm_num)
  have hb := low_cut_leakage (a.state_nonneg i) (a.extended_proj i) (half_pos gamma_pos)
    le_rfl (sq_pos_of_pos gamma_pos) ht rfl (a.high_proj i) le_rfl
  have he : ((kappa / 512)⁻¹)^2 * ((gamma / 2)⁻¹ * gamma^2) = (1/2:ℝ)^81 := by
    norm_num [kappa, gamma]
  rw [he] at hb
  exact hb

theorem trimmed_expansion (i : Fin n) (hQ : IsStarProjection Q)
    (hp : IsStarProjection p) (hle : p ≤ trim Q (a.high i) cap)
    (hr : 2 * p.rank ≤ (trim Q (a.high i) cap).rank) :
    (1 / 2 : ℝ) ^ 30 * (normalizedTrace p).re ≤ matrixCoordinateEnergy U p := by
  have hrank := (trim_rank hQ (a.high_proj i) cap_lt).trans (a.high_rank i)
  have hc := a.compression i p hp (hr.trans hrank)
  have ht := trim_angle hQ (a.high_proj i) cap_lt hp hle
  have hh := trace_le_of_compress hp (angle_transfer
    (matrixClosedLowSpectralCut_isStarProjection _ _).one_sub (a.high_proj i)
    (by positivity) (a.high_leakage i) hp ht)
  have hb : (1 / 2 : ℝ) ^ 30 ≤ kappa / 512 - 3 * (2 * ((1/2:ℝ)^81 + cap)) := by
    norm_num [kappa, cap]
  have hδ := mul_le_mul_of_nonneg_right hb (matrixTraceReal_nonneg d hp.nonneg)
  have he : (normalizedTrace p).re = matrixTraceReal d p := by
    simp only [normalizedTrace_re, matrixTraceReal]
  rw [he]
  linarith only [hc, hh, hδ]

end Route

end MIPStar.Connes.SmoothCover
