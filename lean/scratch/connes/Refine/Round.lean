module

public import scratch.connes.Refine.Geometry
public import scratch.connes.AltPort.MatrixFamilySpectralCoarea

/-! Choosing a common high spectral level for the images of the low
cuts. The projection mass and the operator bound propagate separately. -/

@[expose] public section
namespace MIPStar.Connes.Refine

open AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {t : ℝ}
variable {X : CMatrix d}

theorem cut_scale (hX : 0 ≤ X) (ht : 0 < t) :
    t • matrixSpectralCut X t ≤ X := by
  have he := smul_le_smul_of_nonneg_left (matrixSpectralCut_le_scaled hX ht) ht.le
  rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at he

theorem cut_lower (hX : 0 ≤ X) (hX1 : X ≤ 1) (ht : 0 ≤ t) :
    X ≤ matrixSpectralCut X t + t • (1 : CMatrix d) := by
  rw [add_comm, ← sub_le_iff_le_add]
  exact (CFC.le_posPart (hX.isSelfAdjoint.sub (matrixSpectralCut_isStarProjection hX.isSelfAdjoint.isHermitian t).isSelfAdjoint)).trans (SmoothCover.cut_rounding hX hX1 ht).2

structure Round (a : History U n) (c : Channel U tolerance) where
  t : ℝ
  interval : t ∈ Set.Icc (1 - 2*width) (1 - width)
  energy : (∑ i, matrixCoordinateEnergy U (matrixSpectralCut (c.symm (a.S i)) t)) ≤ budget

theorem choose_round [NeZero d] [NeZero h] (a : History U n) (c : Channel U tolerance) :
    Nonempty (Round a c) := by
  let Z := fun i => c.symm (a.S i)
  have hi : 1 - 2 * width < 1 - width := by linarith only [width_pos]
  obtain ⟨t,ht,he⟩ := exists_matrixFamilySpectralCut_energy_le Z
    (fun i => Matrix.nonneg_iff_posSemidef.mp (c.symm_pos (a.S_proj i).nonneg))
    U _ _ edge_pos hi
  refine ⟨t, ht, he.trans (le_trans ?_ spectral_budget)⟩
  rw [show 1 - width - (1 - 2*width) = width by ring]
  apply div_le_div_of_nonneg_right _ width_pos.le
  apply Real.sqrt_le_sqrt
  have hm : (∑ i, (normalizedTrace (Z i)).re) ≤ 8/3 := by
    unfold Z
    simp only [c.symm_trace]
    exact (Finset.sum_le_sum fun i _ => a.S_mass i).trans a.mass
  have hx := edge_pos
  exact mul_le_mul (div_le_div_of_nonneg_right hm (by positivity))
    (c.energy_bound _ (fun i => (a.S_proj i).nonneg) (inv_pos.mpr first_level) a.S_sum)
    (Finset.sum_nonneg (fun i _ => matrixCoordinateEnergy_nonneg _ _)) (by positivity)

namespace Round

variable {a : History U n} {c : Channel U tolerance} (b : Round a c)

noncomputable abbrev Q (i : Fin n) := matrixSpectralCut (c.symm (a.S i)) b.t

theorem proj (i : Fin n) : IsStarProjection (b.Q i) :=
  matrixSpectralCut_isStarProjection (c.symm_pos (a.S_proj i).nonneg).isSelfAdjoint.isHermitian _

theorem high (i : Fin n) : (1 - 2 * width) • b.Q i ≤ c.symm (a.S i) :=
  (smul_le_smul_of_nonneg_right b.interval.1 (b.proj i).nonneg).trans
    (cut_scale (c.symm_pos (a.S_proj i).nonneg) (edge_pos.trans_le b.interval.1))

theorem mass (i : Fin n) :
    (1 - 2 * width) * (normalizedTrace (b.Q i)).re ≤ (normalizedTrace (a.F i)).re := by
  have ht := normalizedTrace_re_mono (b.high i)
  rw [normalizedTrace_real_smul, c.symm_trace] at ht
  exact ht.trans (a.S_mass i)

theorem total : (∑ i, (normalizedTrace (b.Q i)).re) ≤ 3 := by
  have hh := (Finset.sum_le_sum fun i _ => b.mass i).trans a.mass
  rw [← Finset.mul_sum] at hh
  apply le_of_mul_le_mul_left _ edge_pos
  exact hh.trans (by norm_num [width])

theorem bounded : (∑ i, b.Q i) ≤ rad⁻¹ • (1 : CMatrix d) := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => b.high i)
  rw [← Finset.smul_sum, ← map_sum] at he
  have hl := he.trans (c.symm_mono a.S_sum)
  rw [← Complex.coe_smul ((2 * rad)⁻¹), map_smul, Complex.coe_smul, c.symm_one] at hl
  have ht := smul_le_smul_of_nonneg_left hl (inv_nonneg.mpr edge_pos.le)
  rw [inv_smul_smul₀ edge_pos.ne', smul_smul] at ht
  exact ht.trans (smul_le_smul_of_nonneg_right (by norm_num [width,rad]) zero_le_one)

end Round

end MIPStar.Connes.Refine
