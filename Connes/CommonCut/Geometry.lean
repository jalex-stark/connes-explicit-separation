module

public import Connes.CommonCut.Route
public import Connes.RootCover.Energy
public import Connes.Wide.Endpoint
public import Connes.Resolve.Inverse

@[expose] public section
/-! The estimates of Resolve.Geometry for the zero initial state.
Only the selected projections enter the energy calculation. -/

namespace MIPStar.Connes.CommonCut

namespace Route

open ThomGame.Analysis
open Wide (outside outside_proj)
open Wide (lam endpoint)
open Cover (state)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {γ β ν η ρ : ℝ} {sch : Schedule γ β ν η ρ}
variable (a : Route sch U n)

noncomputable abbrev extended : ℕ → CMatrix d := matrixExtendFiniteFamily a.F
noncomputable abbrev D (i : Fin n) : CMatrix d :=
  matrixResolventDifferenceFamily (lam γ) 0 a.extended i
noncomputable abbrev S (i : Fin n) := matrixSpectralCut (a.D i) (2 * γ)
theorem extended_proj : ∀ i, IsStarProjection (a.extended i) :=
  matrixExtendFiniteFamily_projection a.F a.proj

theorem state_nonneg (i : ℕ) : 0 ≤ state 0 a.F i :=
  matrixProjectionPartialSum_nonneg (le_refl 0) a.extended a.extended_proj i

theorem positive (i : Fin n) : 0 ≤ a.D i :=
  matrixResolventDifferenceFamily_nonneg sch.lam_pos (le_refl 0) a.extended a.extended_proj i

theorem D_sum : (∑ i, a.D i) ≤ 1 := by
  unfold D
  rw [Fin.sum_univ_eq_sum_range]
  exact matrixResolventDifferenceFamily_sum_le_one sch.lam_pos
    (le_refl 0) a.extended a.extended_proj n

theorem D_le (i : Fin n) : a.D i ≤ 1 :=
  (Finset.single_le_sum (f := a.D) (fun j _ => a.positive j) (Finset.mem_univ i)).trans a.D_sum

theorem D_rank (i : Fin n) : (a.D i).rank ≤ (a.F i).rank := by
  have he := matrixProjectionResolventDifference_rank_le sch.lam_pos
    (a.state_nonneg i) (a.extended_proj i)
  exact he.trans (by rw [extended, matrixExtendFiniteFamily_apply])

theorem S_proj (i : Fin n) : IsStarProjection (a.S i) :=
  matrixSpectralCut_isStarProjection (a.positive i).isSelfAdjoint.isHermitian _

theorem S_mass (i : Fin n) : (normalizedTrace (a.S i)).re ≤ (normalizedTrace (a.F i)).re :=
  matrixProjection_rank_trace_mono (a.S_proj i) (a.proj i)
    ((matrixSpectralCut_rank_le (a.positive i).isSelfAdjoint.isHermitian sch.level).trans
      (a.D_rank i))

theorem S_sum : (∑ i, a.S i) ≤ (2 * γ)⁻¹ • (1 : CMatrix d) := by
  refine (Finset.sum_le_sum (fun i _ => matrixSpectralCut_le_scaled (a.positive i)
    sch.level)).trans ?_
  rw [← Finset.smul_sum]
  exact smul_le_smul_of_nonneg_left a.D_sum (inv_nonneg.mpr sch.level.le)

theorem leakage (i : Fin n) :
    outside (state 0 a.F i) ≤ (2:ℝ) • ((1/2:ℝ)^10 • (1 : CMatrix d) + (1 - a.S i)) := by
  have hs := a.S_proj i
  have hl := Resolve.leakage (a.state_nonneg i) (a.extended_proj i)
    sch.lam_pos (by norm_num : (0:ℝ) < 1/16) sch.level (S := a.S i) rfl
  exact SmoothCover.split_projection (outside_proj _) hs (by positivity)
    (hl.trans (smul_le_smul_of_nonneg_right sch.leakage hs.nonneg))

variable [NeZero d]

theorem root_energy :
    (∑ i, matrixCoordinateEnergy U (CFC.sqrt (a.D i))) ≤ 20/lam γ * (3*η) := by
  have h := RootCover.energy_bound sch.lam_pos a.extended a.extended_proj U n
  rw [extended,matrixExtendFiniteFamily_sum a.F (matrixCoordinateEnergy U)] at h
  exact h.trans (mul_le_mul_of_nonneg_left a.energy (div_nonneg (by norm_num) sch.lam_pos.le))

theorem root_variance (c : Channel U β) {s : ℝ} (hs : 0 < s) (hl : s^2 = 2*γ) :
    (∑ i, c.variance (Refine.cap (CFC.sqrt (a.D i)) (s/2))) ≤ ν := by
  refine le_trans (b := 16*ν*(1:ℝ)/16) ?_ (by linarith)
  refine RootCover.variance c a.positive a.D_sum hs a.root_energy ?_
  rw [show (2*s)^2 = 8*γ by linarith only [hl]]
  convert sch.variance using 1
  ring

theorem missing : (normalizedTrace (1 - ∑ i, a.D i)).re ≤ γ/2 := by
  have h₀ := matrixPositiveResolvent_mul_shift sch.lam_pos (le_refl (0 : CMatrix d))
  rw [add_zero,mul_smul_comm,mul_one] at h₀
  have hs := a.state_nonneg n
  rw [state,matrixExtendFiniteFamily_total,zero_add] at hs
  have he := normalizedTrace_re_mono (endpoint sch.rad hs)
  rw [normalizedTrace_add,Complex.add_re,normalizedTrace_real_smul (γ/4),normalizedTrace_one,
    Complex.one_re,mul_one] at he
  unfold D
  rw [Fin.sum_univ_eq_sum_range,matrixResolventDifferenceFamily_sum,smul_sub,h₀,
    sub_sub_cancel,extended,matrixExtendFiniteFamily_total,zero_add]
  linarith only [he,a.terminal]

end Route
end MIPStar.Connes.CommonCut
