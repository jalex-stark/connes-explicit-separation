import LeanMipstar.Microstate.Trace
import LeanMipstar.QInfo.TraceNorm
import LeanMipstar.Game.Basic
import Mathlib
import LeanMipstar.Game.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.MeanInequalitiesPow
import LeanMipstar.QInfo.Helstrom
import Mathlib.Tactic.FunProp
import Mathlib.Computability.PartrecCode
import LeanMipstar.QInfo.PartialTrace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A matrix estimate for passing from order-four moments to unitary
approximations of a partial group multiplication table. There is no
bound on the operator norms of the original matrices. -/
namespace MIPStar.ConnesRound

open Microstate Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {I : Type} [Fintype I]

/-- Normalized squared Hilbert–Schmidt distance to zero. -/
def q (A : Mat I) : ℝ := tr (Aᴴ * A)

theorem q_pos (A : Mat I) : 0 ≤ q A := tr_pos (posSemidef_conjTranspose_mul_self A)

theorem q_adj (A : Mat I) : q Aᴴ = q A := by
  rw [q, q, conjTranspose_conjTranspose, rotate]

theorem q_symm (A B : Mat I) : q (A - B) = q (B - A) := by
  rw [← neg_sub B A, q, q, conjTranspose_neg, neg_mul_neg]

theorem q_split (A B C : Mat I) : q (A - C) ≤ 2 * (q (A - B) + q (B - C)) := by
  have h := q_pos (A - B - (B - C))
  simp only [q, conjTranspose_sub, sub_mul, mul_sub, tr_sub] at h ⊢
  linarith

theorem tr_adj (A : Mat I) : tr Aᴴ = tr A := by simp [tr]

theorem q_expand (A B : Mat I) : q (A - B) = q A + q B - 2 * tr (Aᴴ * B) := by
  have h := tr_adj (Aᴴ * B)
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
  simp only [q, conjTranspose_sub, sub_mul, mul_sub, tr_sub, h]
  ring

variable [DecidableEq I]

theorem q_left (U : unitary (Mat I)) (A : Mat I) : q (U.val * A) = q A := by
  have h : U.valᴴ * U.val = 1 := U.prop.1
  rw [q, q, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ, h, one_mul]

theorem q_right (U : unitary (Mat I)) (A : Mat I) : q (A * U.val) = q A := by
  have h : U.val * U.valᴴ = 1 := U.prop.2
  rw [← q_adj, conjTranspose_mul, q, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U.val, h, one_mul,
    rotate, q]

end
end MIPStar.ConnesRound
