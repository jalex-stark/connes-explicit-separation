import Connes.CrownTwirlBound
import Connes.RootSOS.HeatBridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import GaoYuZhi.Interface

/-! FINITE2 (3). The same finite heat lemma applies to the five cyclic averages
and to the shears. The results are combined only after bounding each separately. -/

namespace MIPStar.Connes.Crown

open AltPort RootSOS Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} {s β δ : ℝ} {n : ℕ}

/-- Finite power of the lazy channel. -/
abbrev heat (U : Fin h → UnitaryMatrix d) (n : ℕ) := matrixLazyMarkov U ^ n

variable [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}

omit [NeZero d] in
theorem heat_op (U : Fin h → UnitaryMatrix d) (n : ℕ) {X : CMatrix d}
    (h : matrixOpNorm X ≤ 1) : matrixOpNorm (heat U n X) ≤ 1 :=
  (matrixLazyMarkov_pow_matrixOpNorm_le U n X).trans h

omit [NeZero h] in
theorem heat_adj (U : Fin h → UnitaryMatrix d) (n : ℕ) (X Y : CMatrix d) :
    (metric d).dot (heat U n X) Y = (metric d).dot X (heat U n Y) := by
  induction n generalizing X Y with
  | zero => simp only [heat, pow_zero, Module.End.one_apply]
  | succ n ih =>
    have m (X Y : CMatrix d) : (metric d).dot (matrixLazyMarkov U X) Y =
        (metric d).dot X (matrixLazyMarkov U Y) := by
      rw [metric_complex, metric_complex, matrixLazyMarkov_pairing]
    rw [show heat U (n+1) X = matrixLazyMarkov U (heat U n X) by
          rw [heat, pow_succ', Module.End.mul_apply],
        m, ih, heat, heat, pow_succ, Module.End.mul_apply]

namespace Base

variable {B : Base d}

/-- First smooth in the shear directions, then average the three rotations. -/
def middle (B : Base d) (n : ℕ) (X : CMatrix d) :=
  rotateMap B.r (heat B.shears n X)

end Base
end
end MIPStar.Connes.Crown
