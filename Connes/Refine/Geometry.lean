module

public import Connes.Refine.History
public import Connes.Refine.Variance

/-! Resolvent increments and their supports. The terminal low cut is
at 2⁻⁷⁵ while the first rounding is at 2⁻⁵⁸. -/

@[expose] public section
namespace MIPStar.Connes.Refine.History

open ThomGame.Analysis Cover
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable (a : History U n)

noncomputable abbrev extended : ℕ → CMatrix d := matrixExtendFiniteFamily a.F
noncomputable abbrev D (i : Fin n) : CMatrix d :=
  matrixResolventDifferenceFamily weight a.B a.extended i
noncomputable abbrev S (i : Fin n) := matrixSpectralCut (a.D i) (2 * rad)
noncomputable abbrev outside (i : Fin n) :=
  1 - matrixClosedLowSpectralCut (state a.B a.F i) (kappa / 512)

theorem extended_proj : ∀ i, IsStarProjection (a.extended i) :=
  matrixExtendFiniteFamily_projection a.F a.proj

theorem state_nonneg (i : ℕ) : 0 ≤ state a.B a.F i :=
  matrixProjectionPartialSum_nonneg a.base.nonneg a.extended a.extended_proj i

theorem positive (i : Fin n) : 0 ≤ a.D i :=
  matrixResolventDifferenceFamily_nonneg weight_pos a.base.nonneg a.extended a.extended_proj i

theorem D_sum : (∑ i, a.D i) ≤ 1 := by
  unfold D
  rw [Fin.sum_univ_eq_sum_range]
  exact matrixResolventDifferenceFamily_sum_le_one weight_pos
    a.base.nonneg a.extended a.extended_proj n

theorem D_le (i : Fin n) : a.D i ≤ 1 :=
  (Finset.single_le_sum (f := a.D) (fun j _ => a.positive j) (Finset.mem_univ i)).trans a.D_sum

theorem D_rank (i : Fin n) : (a.D i).rank ≤ (a.F i).rank := by
  have he := matrixProjectionResolventDifference_rank_le weight_pos
    (a.state_nonneg i) (a.extended_proj i)
  exact he.trans (by rw [extended, matrixExtendFiniteFamily_apply])

theorem S_proj (i : Fin n) : IsStarProjection (a.S i) :=
  matrixSpectralCut_isStarProjection (a.positive i).isSelfAdjoint.isHermitian _

theorem S_mass (i : Fin n) : (normalizedTrace (a.S i)).re ≤ (normalizedTrace (a.F i)).re :=
  matrixProjection_rank_trace_mono (a.S_proj i) (a.proj i)
    ((matrixSpectralCut_rank_le (a.positive i).isSelfAdjoint.isHermitian first_level).trans
      (a.D_rank i))

theorem S_sum : (∑ i, a.S i) ≤ (2 * rad)⁻¹ • (1 : CMatrix d) := by
  refine (Finset.sum_le_sum (fun i _ => matrixSpectralCut_le_scaled (a.positive i)
    first_level)).trans ?_
  rw [← Finset.smul_sum]
  exact smul_le_smul_of_nonneg_left a.D_sum (inv_nonneg.mpr first_level.le)

theorem leakage (i : Fin n) :
    a.outside i ≤ (2:ℝ) • ((1/2:ℝ)^34 • (1 : CMatrix d) + (1 - a.S i)) := by
  have ht : 0 < kappa / 512 := div_pos kappa_pos (by norm_num)
  have hs := a.S_proj i
  have hl := low_cut_leakage (a.state_nonneg i) (a.extended_proj i)
    first_level le_rfl weight_pos ht rfl hs le_rfl
  rw [show ((kappa / 512)⁻¹)^2 * ((2*rad)⁻¹ * weight) = (1/2:ℝ)^34 by
    norm_num [weight, stop, rad, kappa]] at hl
  exact SmoothCover.split_projection
    (matrixClosedLowSpectralCut_isStarProjection _ _).one_sub hs (by positivity) hl

variable [NeZero d]

theorem D_energy :
    (∑ i, matrixCoordinateEnergy U (a.D i)) ≤ 40 / weight * (9 * accuracy) := by
  have h := SmoothCover.energy_bound weight_pos a.base a.extended a.extended_proj U n
  rw [extended, matrixExtendFiniteFamily_sum a.F (matrixCoordinateEnergy U)] at h
  exact h.trans (mul_le_mul_of_nonneg_left a.energy (div_nonneg (by norm_num) weight_pos.le))

theorem D_variance (c : Channel U tolerance) :
    (∑ i, c.variance (a.D i)) ≤ varBound := by
  refine (c.variance_sum a.D a.positive a.D_sum).trans (le_trans ?_ variance_budget)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left a.D_energy (by norm_num)) le_rfl)
    le_rfl

theorem missing : (normalizedTrace (1 - ∑ i, a.D i)).re ≤ 2 * rad := by
  have hstart := normalizedTrace_re_mono
    (matrixPositiveResolvent_projection_missing_le weight_pos a.base)
  have hend := matrixPositiveResolvent_low_cut_trace_le stop_pos (a.state_nonneg n)
  have he : (normalizedTrace (1 - ∑ i, a.D i)).re =
      (normalizedTrace (1 - weight • matrixPositiveResolvent weight a.B)).re +
      (normalizedTrace (weight • matrixPositiveResolvent weight (state a.B a.F n))).re := by
    unfold D
    rw [Fin.sum_univ_eq_sum_range, matrixResolventDifferenceFamily_sum, smul_sub,
      sub_sub_eq_add_sub, normalizedTrace_sub, normalizedTrace_add,
      normalizedTrace_sub, Complex.sub_re, Complex.add_re, Complex.sub_re]
    unfold state extended
    ring
  change (normalizedTrace (weight • matrixPositiveResolvent weight (state a.B a.F n))).re ≤ _ at hend
  linarith only [he, hstart, hend, a.terminal, show stop ≤ rad by norm_num [stop,rad]]

end MIPStar.Connes.Refine.History
