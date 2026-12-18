module

public import scratch.connes.Refine.Coverage
public import scratch.connes.Refine.Scaled

/-! First high cut with the enlarged channel tolerance. The coarea
energy budget here is intermediate, prior to a second rounding. -/

@[expose] public section
namespace MIPStar.Connes.FineCut

open AltPort Refine
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

set_option exponentiation.threshold 2048

noncomputable def beta : ℝ := (1/2)^372
noncomputable def before : ℝ := (1/2)^273
noncomputable def motion : ℝ := (1/2)^242
noncomputable def margin : ℝ := (1/2)^12

theorem margin_pos : 0 < margin := by norm_num [margin]
theorem margin_edge : 0 < 1 - 2*margin := by norm_num [margin]

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {a : History U n} {c : Channel U beta}

structure First (a : History U n) (c : Channel U beta) where
  t : ℝ
  interval : t ∈ Set.Icc (1 - 2*width) (1 - width)
  energy : (∑ i, matrixCoordinateEnergy U (matrixSpectralCut (c.symm (a.S i)) t)) ≤ before

theorem first [NeZero d] [NeZero h] (a : History U n) (c : Channel U beta) :
    Nonempty (First a c) := by
  let Z := fun i => c.symm (a.S i)
  have hi : 1 - 2 * width < 1 - width := by linarith only [width_pos]
  obtain ⟨t,ht,he⟩ := exists_matrixFamilySpectralCut_energy_le Z
    (fun i => Matrix.nonneg_iff_posSemidef.mp (c.symm_pos (a.S_proj i).nonneg))
    U _ _ edge_pos hi
  refine ⟨t, ht, he.trans ?_⟩
  rw [show 1 - width - (1 - 2*width) = width by ring]
  have hm : (∑ i, (normalizedTrace (Z i)).re) ≤ 8/3 := by
    unfold Z
    simp only [c.symm_trace]
    exact (Finset.sum_le_sum fun i _ => a.S_mass i).trans a.mass
  have hx := edge_pos
  apply (div_le_iff₀ width_pos).mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by norm_num [before]) width_pos.le, ?_⟩
  exact (mul_le_mul (div_le_div_of_nonneg_right hm (by positivity))
    (c.energy_bound _ (fun i => (a.S_proj i).nonneg) (inv_pos.mpr first_level) a.S_sum)
    (Finset.sum_nonneg (fun i _ => matrixCoordinateEnergy_nonneg _ _)) (by positivity)).trans
      (by norm_num [width,rad,before,beta])

namespace First

variable (b : First a c)

noncomputable abbrev R (i : Fin n) := matrixSpectralCut (c.symm (a.S i)) b.t

theorem proj (i : Fin n) : IsStarProjection (b.R i) :=
  matrixSpectralCut_isStarProjection (c.symm_pos (a.S_proj i).nonneg).isSelfAdjoint.isHermitian _

theorem high (i : Fin n) : (1 - 2 * width) • b.R i ≤ c.symm (a.S i) :=
  (smul_le_smul_of_nonneg_right b.interval.1 (b.proj i).nonneg).trans
    (cut_scale (c.symm_pos (a.S_proj i).nonneg) (edge_pos.trans_le b.interval.1))

theorem mass (i : Fin n) :
    (1 - 2 * width) * (normalizedTrace (b.R i)).re ≤ (normalizedTrace (a.F i)).re := by
  have ht := normalizedTrace_re_mono (b.high i)
  rw [normalizedTrace_real_smul, c.symm_trace] at ht
  exact ht.trans (a.S_mass i)

theorem total : (∑ i, (normalizedTrace (b.R i)).re) ≤ 11/4 := by
  have hh := (Finset.sum_le_sum fun i _ => b.mass i).trans a.mass
  rw [← Finset.mul_sum] at hh
  apply le_of_mul_le_mul_left _ edge_pos
  exact hh.trans (by norm_num [width])

theorem bounded : (∑ i, b.R i) ≤ (3/4 * rad⁻¹) • (1 : CMatrix d) := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => b.high i)
  rw [← Finset.smul_sum, ← map_sum] at he
  have hl := he.trans (c.symm_mono a.S_sum)
  rw [← Complex.coe_smul ((2 * rad)⁻¹), map_smul, Complex.coe_smul, c.symm_one] at hl
  have ht := smul_le_smul_of_nonneg_left hl (inv_nonneg.mpr edge_pos.le)
  rw [inv_smul_smul₀ edge_pos.ne', smul_smul] at ht
  exact ht.trans (smul_le_smul_of_nonneg_right (by norm_num [width,rad]) zero_le_one)

theorem sum_le : (∑ i, b.R i) ≤ rad⁻¹ • (1 : CMatrix d) :=
  b.bounded.trans (smul_le_smul_of_nonneg_right (by norm_num [rad]) zero_le_one)

end First

variable [NeZero d]

theorem variance_first (a : History U n) (c : Channel U beta) :
    (∑ i, c.variance (a.D i)) ≤ varBound := by
  refine (c.variance_sum a.D a.positive a.D_sum).trans ?_
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left a.D_energy
    (by norm_num : (0:ℝ) ≤ 2*1024^2)) le_rfl) le_rfl).trans
    (by norm_num [weight,stop,accuracy,beta,varBound])

theorem First.variance (b : First a c) : (∑ i, c.variance (b.R i)) ≤ motion := by
  let X := fun i => rad • b.R i
  have hX : (∑ i, X i) ≤ 1 := by
    have ht := smul_le_smul_of_nonneg_left b.sum_le rad_pos.le
    rw [smul_smul,mul_inv_cancel₀ rad_pos.ne',one_smul,Finset.smul_sum] at ht
    exact ht
  have hv := c.variance_sum X (fun i => smul_nonneg rad_pos.le (b.proj i).nonneg) hX
  simp only [X,c.variance_scale,energy_scale U rad_pos,← Finset.mul_sum] at hv
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos rad_pos)
  refine hv.trans ?_
  have hh := mul_le_mul_of_nonneg_left b.energy (sq_nonneg rad)
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2*1024^2))
    le_rfl) le_rfl).trans ?_
  norm_num [rad,beta,before,motion]

end MIPStar.Connes.FineCut
