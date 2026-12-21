import Connes.LiftCut.Embed
import Deprecated.Connes.Spare.Channel
import Deprecated.Connes.Direct.Regular
import Deprecated.Connes.HalfStack.Dimension

/-! Declarations formerly in `Connes.LiftCut.Embed` that no main theorem uses. -/

/-! The polar support and the left modulus under physical enlargement. -/
namespace MIPStar.Connes.LiftCut

open Matrix AltPort Crown Terminal
open Spare (Recovered)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n d h : ℕ}

variable {L : Matrix (Fin n) (Fin m) ℂ} {X : Matrix (Fin m) (Fin d) ℂ}

theorem radius_trace (r : ℕ) (hi : Lᴴ*L = 1) (X : Matrix (Fin m) (Fin d) ℂ) :
    matrixTraceReal r (radius L X) = matrixTraceReal r (matrixRectAbs Xᴴ) := by
  rw [radius,matrixTraceReal_mul_comm,←Matrix.mul_assoc,hi,Matrix.one_mul]

end
end MIPStar.Connes.LiftCut
