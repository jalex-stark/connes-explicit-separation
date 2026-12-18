module

public import Connes.LiftCut.Regular
public import Connes.GyzInterface

@[expose] public section
/-! Saturation of a clipped column at a high input singular value.
Scale by sixteen. Values above the cutoff become exactly one, so the
clipped column is an isometry on a source projection of large rank. -/
namespace MIPStar.Connes.HighClip
open Matrix ThomGame.Analysis Crown Terminal
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {m n d h : ℕ}

def clip (T : Matrix (Fin m) (Fin d) ℂ) := matrixRectClamp ((16:ℝ) • T)
def large (T : Matrix (Fin m) (Fin d) ℂ) :=
  matrixSpectralCut (matrixRectAbs ((16:ℝ) • T)) 1

theorem small (T : Matrix (Fin m) (Fin d) ℂ) : Move.Small (clip T) := by
  refine ⟨matrixRectClamp_gram_le_one _,?_⟩
  have h := matrixRectClamp_gram_le_one ((16:ℝ) • T)ᴴ
  rwa [matrixRectClamp_conjTranspose,conjTranspose_conjTranspose] at h

theorem clipped_energy (r : ℕ) (U : Fin h → UnitaryMatrix d) (W : Fin h → UnitaryMatrix m)
    (T : Matrix (Fin m) (Fin d) ℂ) :
    matrixIntertwiningEnergy r U W (clip T) ≤ 256 * matrixIntertwiningEnergy r U W T := by
  refine (matrixIntertwiningEnergy_clamp_le r U W ((16:ℝ) • T)).trans_eq ?_
  rw [LiftCut.scale_energy]
  norm_num

theorem proj (T : Matrix (Fin m) (Fin d) ℂ) : IsStarProjection (large T) :=
  matrixSpectralCut_isStarProjection (matrixRectAbs_isHermitian _) _

theorem saturate (T : Matrix (Fin m) (Fin d) ℂ) :
    matrixRectAbs (clip T)*large T = large T := by
  let A := matrixRectAbs ((16:ℝ) • T)
  rw [clip,large,matrixRectClamp_abs,matrixSpectralCut,← cfc_mul _ _ A
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  by_cases h : 1 ≤ x
  · simp only [min_eq_right h,one_mul]
  simp [spectralStep,h]

theorem covers [NeZero d] (T : Matrix (Fin m) (Fin d) ℂ) :
    1 - matrixTraceReal d (large T) ≤
      256/127 * (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - Tᴴ*T)⁺).re := by
  let A := matrixRectAbs ((16:ℝ) • T)
  have hA : IsHermitian A := matrixRectAbs_isHermitian _
  have hp : 0 ≤ A := matrixRectAbs_nonneg _
  have hone : cfc (fun _ : ℝ => (1:ℝ)) A = 1 := cfc_const_one ℝ A hA
  have hid : cfc (fun t : ℝ => t) A = A := cfc_id' ℝ A hA
  have hq : cfc (fun t : ℝ => (1/256)*t^2) A = Tᴴ*T := by
    rw [cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _),
      cfc_pow (fun t : ℝ => t) 2 A continuous_id.continuousOn,hid,pow_two]
    unfold A
    rw [matrixRectAbs_mul_self,conjTranspose_smul,star_trivial,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul]
    norm_num
  have hr : ((1/2:ℝ) • (1:CMatrix d) - Tᴴ*T)⁺ =
      cfc (fun t : ℝ => max (1/2 - 1/256*t^2) 0) A := by
    have hc : cfc (fun t : ℝ => 1/2 - 1/256*t^2) A = (1/2:ℝ) • (1:CMatrix d) - Tᴴ*T := by
      rw [cfc_sub _ _ A continuous_const.continuousOn (A.finite_real_spectrum.continuousOn _),hq]
      exact congrArg (fun Z => Z - Tᴴ*T) ((cfc_const (1/2:ℝ) A hA).trans
        (Algebra.algebraMap_eq_smul_one _))
    rw [matrix_posPart_eq_cfc,←hc]
    exact (cfc_comp' (fun t : ℝ => max t 0) _ A
      (by fun_prop) (A.finite_real_spectrum.continuousOn _) hA).symm
  have h (x : ℝ) (hx : x ∈ spectrum ℝ A) :
      1 - spectralStep 1 x ≤ (256/127)*max (1/2-1/256*x^2) 0 := by
    by_cases hy : 1 ≤ x
    · rw [spectralStep,ite_eq_left hy,sub_self]
      exact mul_nonneg (by norm_num) (le_max_right _ _)
    rw [spectralStep,ite_eq_right hy]
    have he : x*x ≤ 1*1 := mul_self_le_mul_self (spectrum_nonneg_of_nonneg hp hx) (le_of_not_ge hy)
    linarith only [he, le_max_left (1/2-1/256*x^2) (0:ℝ)]
  have hh := cfc_mono (a:=A) h (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)
  rw [cfc_sub _ _ A continuous_const.continuousOn (A.finite_real_spectrum.continuousOn _),
    hone,cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _),←hr] at hh
  have ht := matrixTraceReal_mono d hh
  rw [matrixTraceReal_sub,Move.trace_one,matrixTraceReal_real_smul] at ht
  rw [normalizedTrace_re]
  exact ht

end
end MIPStar.Connes.HighClip
