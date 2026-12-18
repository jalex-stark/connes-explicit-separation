module

public import scratch.connes.FineCut.First
public import scratch.connes.FineCut.Coarea

/-!
# A second threshold farther from one

The first projections R have tiny variance. This bounds their squared
movement through the symmetric channel. Applying the sharpened coarea
estimate to J(R) gives a second family Q at the final overlap budget.
-/

@[expose] public section
namespace MIPStar.Connes.FineCut

open AltPort Refine
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

set_option exponentiation.threshold 2048

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {a : History U n} {c : Channel U beta}

theorem variance_distance (c : Channel U beta) {p : CMatrix d} (hp : IsStarProjection p) :
    hsNorm (c.symm p - p)^2 ≤ 2*c.variance p := by
  have hx := c.symm_pos hp.nonneg
  have hu := normalizedTrace_mul_re_mono hx (c.symm_le_one hp.le_one)
  rw [mul_one,c.symm_trace] at hu
  rw [hsNorm_sub_sq_selfAdjoint hx.isSelfAdjoint hp.isSelfAdjoint,Channel.variance,
    hp.isIdempotentElem.eq, normalizedTrace_mul_comm (c.symm p) p]
  linarith only [hu]

structure Second (b : First a c) where
  t : ℝ
  interval : t ∈ Set.Icc (1 - 2*margin) (1 - margin)
  energy : (∑ i, matrixCoordinateEnergy U (matrixSpectralCut (c.symm (b.R i)) t)) ≤ budget

theorem second [NeZero d] [NeZero h] (b : First a c) : Nonempty (Second b) := by
  let Y := fun i => c.symm (b.R i)
  have hi : 1 - 2*margin < 1 - margin := by linarith only [margin_pos]
  obtain ⟨t,ht,he⟩ := choose_cut Y b.R
    (fun i => (c.symm_pos (b.proj i).nonneg).isSelfAdjoint.isHermitian)
    b.proj U margin_pos (by norm_num [margin]) le_rfl hi
  have hd : (∑ i, hsNorm (Y i - b.R i)^2) ≤ 2*motion := by
    refine (Finset.sum_le_sum fun i _ => variance_distance c (b.proj i)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left b.variance (by norm_num)
  have hv : (∑ i, matrixCoordinateEnergy U (Y i)) ≤ (rad⁻¹*beta)^2 :=
    c.energy_bound b.R (fun i => (b.proj i).nonneg) (inv_pos.mpr rad_pos) b.sum_le
  refine ⟨t,ht,he.trans ?_⟩
  rw [show 1 - margin - (1 - 2*margin) = margin by ring]
  apply (div_le_iff₀ margin_pos).mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg budget_pos.le margin_pos.le,?_⟩
  have hb := div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)) hd) (sq_nonneg margin)
  have hm : 0 ≤ motion := by norm_num [motion]
  refine (mul_le_mul hb hv
    (Finset.sum_nonneg (fun i _ => matrixCoordinateEnergy_nonneg _ _))
    (div_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) hm)) (sq_nonneg _))).trans ?_
  norm_num [beta,margin,rad,budget,motion]

namespace Second

variable {b : First a c} (e : Second b)

noncomputable abbrev Q (i : Fin n) := matrixSpectralCut (c.symm (b.R i)) e.t

theorem proj (i : Fin n) : IsStarProjection (e.Q i) :=
  matrixSpectralCut_isStarProjection (c.symm_pos (b.proj i).nonneg).isSelfAdjoint.isHermitian _

theorem high (i : Fin n) : (1 - 2*margin) • e.Q i ≤ c.symm (b.R i) :=
  (smul_le_smul_of_nonneg_right e.interval.1 (e.proj i).nonneg).trans
    (cut_scale (c.symm_pos (b.proj i).nonneg) (margin_edge.trans_le e.interval.1))

theorem mass (i : Fin n) :
    (1 - 2 * margin) * (normalizedTrace (e.Q i)).re ≤ (normalizedTrace (b.R i)).re := by
  have ht := normalizedTrace_re_mono (e.high i)
  rw [normalizedTrace_real_smul, c.symm_trace] at ht
  exact ht

theorem total : (∑ i, (normalizedTrace (e.Q i)).re) ≤ 3 := by
  have hh := (Finset.sum_le_sum fun i _ => e.mass i).trans b.total
  rw [← Finset.mul_sum] at hh
  apply le_of_mul_le_mul_left _ margin_edge
  exact hh.trans (by norm_num [margin])

theorem bounded : (∑ i, e.Q i) ≤ rad⁻¹ • (1 : CMatrix d) := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => e.high i)
  rw [← Finset.smul_sum, ← map_sum] at he
  have hl := he.trans (c.symm_mono b.bounded)
  rw [← Complex.coe_smul (3/4 * rad⁻¹), map_smul, Complex.coe_smul, c.symm_one] at hl
  have ht := smul_le_smul_of_nonneg_left hl (inv_nonneg.mpr margin_edge.le)
  rw [inv_smul_smul₀ margin_edge.ne', smul_smul] at ht
  exact ht.trans (smul_le_smul_of_nonneg_right (by norm_num [margin,rad]) zero_le_one)

end Second

end MIPStar.Connes.FineCut
