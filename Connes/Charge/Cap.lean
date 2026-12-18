module

public import Connes.GyzInterface

/-! Cap a positive density at one inside a given support projection. -/

@[expose] public section
namespace MIPStar.Connes.Charge

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {m : ℕ} {A P : CMatrix m}

noncomputable def cap (A : CMatrix m) := cfc (fun x : ℝ => min x 1) A
noncomputable abbrev high (A : CMatrix m) := matrixSpectralCut A 1

theorem cap_le (ha : 0 ≤ A) : cap A ≤ A := by
  refine le_trans ?_ (cfc_id' ℝ A ha.isSelfAdjoint).le
  exact cfc_mono (fun x _ => min_le_left x 1) (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)

theorem high_cap (ha : 0 ≤ A) : high A ≤ cap A := by
  unfold high matrixSpectralCut cap
  apply cfc_mono _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
  intro x hx
  by_cases hh : 1 ≤ x
  · simp [spectralStep,hh]
  rw [spectralStep,ite_eq_right hh]
  exact le_min (spectrum_nonneg_of_nonneg ha hx) zero_le_one

theorem cap_support (ha : 0 ≤ A) (hp : IsStarProjection P) (hh : A * P = A) : cap A ≤ P := by
  refine le_trans ?_ (matrixRealSupport_le_projection ha.isSelfAdjoint.isHermitian hp hh)
  unfold cap matrixRealSupport
  apply cfc_mono _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
  intro x _
  by_cases hx : x = 0
  · simp [hx]
  simp only [ite_eq_right hx,min_le_right]

theorem small_cap (ha : 0 ≤ A) : (1-high A) * A * (1-high A) ≤ cap A := by
  have h (x : ℝ) (_ : x ∈ spectrum ℝ A) :
      (1-spectralStep 1 x)*x*(1-spectralStep 1 x) ≤ min x 1 := by
    by_cases he : 1 ≤ x
    · simp [spectralStep,he]
    simp [spectralStep,he,min_eq_left (not_le.mp he).le]
  have he := cfc_mono (a := A) h (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)
  rw [cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_const (1:ℝ) A ha.isSelfAdjoint,map_one,cfc_id' ℝ A ha.isSelfAdjoint] at he
  exact he

theorem high_proj (ha : 0 ≤ A) : IsStarProjection (high A) :=
  matrixSpectralCut_isStarProjection ha.isSelfAdjoint.isHermitian _

theorem cap_pos (ha : 0 ≤ A) : 0 ≤ cap A := (high_proj ha).nonneg.trans (high_cap ha)

end MIPStar.Connes.Charge
