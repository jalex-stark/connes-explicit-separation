module

public import Support.ProjectionOrder

/-! # Support projection and generalized inverse -/

@[expose] public section

namespace MIPStar.Connes.MatrixKit
open Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spectrum is finite, so discontinuities at zero cause no problem. -/
private theorem cfc_prod (f g : ℝ → ℝ) (A : Matrix ι ι ℂ) :
    cfc f A * cfc g A = cfc (fun x ↦ f x * g x) A :=
  (cfc_mul f g A (A.finite_real_spectrum.continuousOn f)
    (A.finite_real_spectrum.continuousOn g)).symm

noncomputable def matrixRealSupport (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ => if t = 0 then (0 : ℝ) else 1) A

noncomputable def matrixRealInv (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ => if t = 0 then (0 : ℝ) else t⁻¹) A

theorem matrixRealSupport_isStarProjection (A : Matrix ι ι ℂ) :
    IsStarProjection (matrixRealSupport A) := by
  unfold matrixRealSupport
  refine isStarProjection_iff'.mpr ⟨?_, IsSelfAdjoint.cfc.star_eq⟩
  rw [cfc_prod]
  apply cfc_congr
  intro t _
  by_cases ht : t = 0 <;> simp [ht]

theorem matrixRealInv_isSelfAdjoint (A : Matrix ι ι ℂ) : IsSelfAdjoint (matrixRealInv A) :=
  IsSelfAdjoint.cfc

private theorem cfc_right_id_mul {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A)
    (f : ℝ → ℝ) : cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [← cfc_prod f (fun x : ℝ ↦ x)]
  exact congrArg (cfc f A * ·) (cfc_id' ℝ A hA.isSelfAdjoint).symm

theorem matrixRealSupport_mul {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    matrixRealSupport A * A = A := by
  rw [matrixRealSupport, cfc_right_id_mul hA]
  refine (cfc_congr ?_).trans (cfc_id' ℝ A hA)
  intro t _
  by_cases ht : t = 0 <;> simp [ht]

theorem mul_matrixRealSupport {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    A * matrixRealSupport A = A := by
  simpa only [star_mul, hA.isSelfAdjoint.star_eq, (matrixRealSupport_isStarProjection A).isSelfAdjoint.star_eq]
    using congrArg star (matrixRealSupport_mul hA)

theorem matrixRealInv_mul {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    matrixRealInv A * A = matrixRealSupport A := by
  rw [matrixRealInv, cfc_right_id_mul hA, matrixRealSupport]
  apply cfc_congr
  intro t _
  by_cases ht : t = 0 <;> simp [ht]

theorem mul_matrixRealInv {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    A * matrixRealInv A = matrixRealSupport A := by
  simpa only [star_mul, hA.isSelfAdjoint.star_eq, (matrixRealInv_isSelfAdjoint A).star_eq,
    (matrixRealSupport_isStarProjection A).isSelfAdjoint.star_eq] using
    congrArg star (matrixRealInv_mul hA)

theorem matrixRealInv_mul_support (A : Matrix ι ι ℂ) :
    matrixRealInv A * matrixRealSupport A = matrixRealInv A := by
  rw [matrixRealSupport, matrixRealInv, cfc_prod]
  apply cfc_congr
  intro t _
  by_cases ht : t = 0 <;> simp [ht]

theorem matrixRealSupport_projection {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    matrixRealSupport P = P := by
  refine (cfc_congr ?_).trans (cfc_id' ℝ P hP.isSelfAdjoint)
  intro t ht
  have h : t = 0 ∨ t = 1 := hP.isIdempotentElem.spectrum_subset ℝ ht
  rcases h with rfl | rfl <;> simp

theorem matrixRealSupport_le_projection {d : Nat} {A b : CMatrix d}
    (hA : Matrix.IsHermitian A) (hb : IsStarProjection b) (hAb : A * b = A) :
    matrixRealSupport A ≤ b := by
  rw [projection_le_iff_mul_eq_left (matrixRealSupport_isStarProjection A) hb,
    ← matrixRealInv_mul hA, mul_assoc, hAb]

end MIPStar.Connes.MatrixKit
