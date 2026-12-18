/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixMarkovProjectionImprovement.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port, see README.md. -/
module

public import GaoYuZhi.MatrixProjectionImprovementStep

/-!
# Projection improvement predicate and basic properties
-/

@[expose] public section
namespace MIPStar.Connes.AltPort

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d h : Nat}

def MatrixProjectionImprovement (U : Fin h → UnitaryMatrix d) (κ α : ℝ) (P F : CMatrix d) : Prop :=
  IsStarProjection F ∧ hsNorm (F - P) ^ 2 ≤ 36 * κ⁻¹ * matrixCoordinateEnergy U P ∧
    (1 / 3 : ℝ) * (normalizedTrace P).re ≤ (normalizedTrace F).re ∧
    (normalizedTrace F).re ≤ (5 / 3 : ℝ) * (normalizedTrace P).re ∧
    matrixCoordinateEnergy U F ≤ α * (normalizedTrace P).re

theorem matrixLazyMarkov_pow_nonneg (U : Fin h → UnitaryMatrix d) (k : Nat)
    (P : CMatrix d) (hP : 0 ≤ P) : 0 ≤ (matrixLazyMarkov U ^ k) P := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact matrixLazyMarkov_nonneg U _ ih

theorem matrixProjectionImprovement_self (U : Fin h → UnitaryMatrix d) (κ α : ℝ) (hκ : 0 < κ)
    {P : CMatrix d} (hP : IsStarProjection P) (he : matrixCoordinateEnergy U P ≤ α * (normalizedTrace P).re) :
    MatrixProjectionImprovement U κ α P P := by
  have ht := (Complex.nonneg_iff.mp (normalizedTrace_nonneg P hP.nonneg)).1
  refine ⟨hP, ?_, ?_, ?_, he⟩
  · simp only [sub_self, hsNorm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (matrixCoordinateEnergy_nonneg U P)
  · linarith
  · linarith

end MIPStar.Connes.AltPort
