import Connes.Move.Energy
import Connes.Move.Round
import Connes.Move.Complete

/-! FINITE2.md §7. The spare dimension absorbs the rank excess even after
integer rounding. We use the same spare space for all recovered algebras. -/
namespace MIPStar.Connes.Move

open Matrix AltPort
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m d h : ℕ}

theorem trace_one (d : ℕ) [NeZero d] : matrixTraceReal d (1 : CMatrix d) = 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp [matrixTraceReal,hd]

end
end MIPStar.Connes.Move
