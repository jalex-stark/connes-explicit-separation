import Connes.CrownCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import GaoYuZhi.Interface

/-! SQUARES §4, a common cut with a single budget including all names and rows.
The selection argument adapts GYZ, commit
714041680d5a7125d0f475d63241e433fce65713, ThomGame/Analysis/
PositiveThresholdSelection.lean and MatrixCommonSpectralCut.lean.
We keep the sum of the costs and include the case of zero error. -/

namespace MIPStar.Connes.Cut

open AltPort Matrix MeasureTheory Finset
open Set (Ioi)
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d k : ℕ}

/-- Passing from T to its left absolute value preserves all residual norms. -/
theorem weighted_norm (T : Matrix (Fin d) (Fin k) ℂ) (Z : CMatrix d) :
    rectHSNorm 1 (Z * matrixRectAbs Tᴴ) = rectHSNorm 1 (Z * T) := by
  have hA := (matrixRectAbs_isHermitian Tᴴ).eq
  have hc : (matrixRectAbs Tᴴ * Zᴴ)ᴴ * (matrixRectAbs Tᴴ * Zᴴ) =
      (Tᴴ * Zᴴ)ᴴ * (Tᴴ * Zᴴ) := by
    rw [conjTranspose_mul, conjTranspose_mul, hA, Matrix.mul_assoc,
      ← Matrix.mul_assoc (matrixRectAbs Tᴴ) (matrixRectAbs Tᴴ),
      matrixRectAbs_mul_self, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← rectHSNorm_conjTranspose, conjTranspose_mul, hA, rectHSNorm_eq_sqrt_gram, hc,
    ← rectHSNorm_eq_sqrt_gram, ← conjTranspose_mul, rectHSNorm_conjTranspose]

/-- The adjoint of the rectangular intertwining error is converted by both
unitaries, so the mirror need not be self-adjoint. -/
theorem weighted_comm (T : Matrix (Fin d) (Fin k) ℂ)
    (U : UnitaryMatrix d) (V : UnitaryMatrix k) :
    rectHSNorm 1 (matrixRectAbs Tᴴ * U.val - U.val * matrixRectAbs Tᴴ) ≤
      Real.sqrt 2 * rectHSNorm 1 (U.val * T - T * V.val) := by
  have h := rectHSNorm_rectAbs_sub_le 1 (Tᴴ * U.val) (V.val * Tᴴ)
  have ht : V.val * (U.val * T - T * V.val)ᴴ * U.val = V.val * Tᴴ - Tᴴ * U.val := by
    have hu : U.valᴴ * U.val = 1 := U.prop.1
    have hv : V.val * V.valᴴ = 1 := V.prop.2
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Matrix.mul_sub,
      Matrix.sub_mul, ← Matrix.mul_assoc V.val V.valᴴ, hv, Matrix.one_mul,
      Matrix.mul_assoc V.val, Matrix.mul_assoc Tᴴ, hu, Matrix.mul_one]
  rw [matrixRectAbs_unitary_left, rectHSNorm_sub_comm 1 (Tᴴ * U.val), ← ht,
    rectHSNorm_two_unitaries, rectHSNorm_conjTranspose] at h
  rwa [← rectHSNorm_unitary_mul 1 U, Matrix.mul_sub,
    ← matrixRectAbs_unitary_right_intertwine] at h

end MIPStar.Connes.Cut
