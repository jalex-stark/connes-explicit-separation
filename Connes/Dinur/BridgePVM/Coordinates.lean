import Connes.Dinur.Bridge

/-! Coordinate measurements and change of basis for finite projectors. -/

noncomputable section
namespace MIPStar.Connes.Dinur.BridgePVM

open MIPStar.Connes.Dinur.Bridge Matrix
open scoped MatrixOrder ComplexOrder

variable {A τ : Type} [Fintype A] [Fintype τ] [DecidableEq τ]

/-- Read the label of the output coordinate. -/
def coordinates [DecidableEq A] (label : τ → A) : Projectors A τ := by
  let D (a : A) : Op τ := diagonal fun j => if a = label j then 1 else 0
  have hsq (a : A) : D a * D a = D a := by
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  refine ⟨D, ?_, ?_, hsq⟩
  · intro a
    have hself : (D a)ᴴ = D a := by
      ext i j
      by_cases h : i = j
      · subst j
        simp [D]
      · simp [D, h, Ne.symm h]
    simpa only [hself, hsq] using (posSemidef_conjTranspose_mul_self (D a)).nonneg
  · ext i j
    by_cases h : i = j
    · subst j
      simp [D, Matrix.sum_apply]
    · simp [D, Matrix.sum_apply, h]

/-- A unitary change of measurement basis preserves all the PVM laws. -/
def changeBasis (P : Projectors A τ) (U : Op τ) (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1) :
    Projectors A τ where
  E a := Uᴴ * P.E a * U
  pos a := ((P.pos a).posSemidef.conjTranspose_mul_mul_same U).nonneg
  sum := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, P.sum, Matrix.mul_one, hl]
  proj a := by
    rw [Matrix.mul_assoc (Uᴴ * P.E a) U, ← Matrix.mul_assoc U,
      ← Matrix.mul_assoc U Uᴴ, hr, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ, P.proj]

/-- Pull back a measurement through the change of basis. -/
theorem changeBasis_eval {ι : Type} (P : Projectors A τ) (U : Op τ)
    (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1) (X : Matrix τ ι ℂ) (a : A) :
    Xᴴ * (changeBasis P U hl hr).E a * X = (U * X)ᴴ * P.E a * (U * X) := by
  simp only [changeBasis, conjTranspose_mul, Matrix.mul_assoc]

end MIPStar.Connes.Dinur.BridgePVM
