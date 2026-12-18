/- Gao–Yu–Zhi, ThomGame/Analysis/FiniteUCPProjectionImprovement.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port, see README.md. -/
module

public import GaoYuZhi.MatrixKit.Extras
public import GaoYuZhi.MatrixMarkovProjectionImprovement

/-!
# Projection improvement from arbitrary completely positive smoothing
-/

@[expose] public section
namespace MIPStar.Connes.AltPort

open scoped CPCompat
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : Nat} [NeZero h]

theorem exists_finiteUCPProjection_improvement_of_not_bad (U : Fin h → UnitaryMatrix d)
    (Φ : CMatrix d →CP CMatrix d)
    (htrace : ∀ X, normalizedTrace (Φ X) = normalizedTrace X)
    (κ α : ℝ) (hκ : 0 < κ) (hα : 0 ≤ α) {P : CMatrix d}
    (hP : IsStarProjection P)
    (hD : ¬FiniteUCPDistanceBad U Φ.toLinearMap κ α P)
    (hE : ¬FiniteUCPEnergyBad U Φ.toLinearMap α P)
    (hthreshold : matrixCoordinateEnergy U P ≤ κ * (normalizedTrace P).re / 64) :
    ∃ F, MatrixProjectionImprovement U κ α P F := by
  by_cases hp₀ : P = 0
  · subst P
    exact ⟨0, matrixProjectionImprovement_self U κ α hκ hP (by simp [matrixCoordinateEnergy])⟩
  by_cases he : matrixCoordinateEnergy U P ≤ α * (normalizedTrace P).re
  · exact ⟨P, matrixProjectionImprovement_self U κ α hκ hP he⟩
  have hbig : α * (normalizedTrace P).re ≤ matrixCoordinateEnergy U P := le_of_not_ge he
  have hdist : hsNorm (P - Φ P) ≤
      2 * (Real.sqrt κ)⁻¹ * Real.sqrt (matrixCoordinateEnergy U P) :=
    le_of_not_gt (fun hd => hD ⟨hP, hp₀, hbig, hd⟩)
  have hdist₂ : hsNorm (Φ P - P) ^ 2 ≤ 4 * κ⁻¹ * matrixCoordinateEnergy U P := by
    rw [hsNorm_sub_comm]
    have hs := (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).2 hdist
    simpa only [mul_pow, inv_pow, Real.sq_sqrt hκ.le,
      Real.sq_sqrt (matrixCoordinateEnergy_nonneg U P), show (2 : ℝ) ^ 2 = 4 by norm_num] using hs
  have henergy : matrixCoordinateEnergy U (Φ P) ≤ α ^ 2 * (normalizedTrace P).re / 36 :=
    le_of_not_gt (fun he => hE ⟨hP, hp₀, he⟩)
  exact exists_matrixProjection_improvement_of_estimates hP
    (Matrix.nonneg_iff_posSemidef.mp (map_nonneg Φ hP.nonneg)) U κ α hκ hα
    (congrArg Complex.re (htrace P)) hdist₂ henergy hthreshold

end MIPStar.Connes.AltPort
