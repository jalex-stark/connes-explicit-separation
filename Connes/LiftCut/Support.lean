import Connes.LiftCut.Rect

/-!
# Rank and displacement from the support of the left modulus

Let S be a projection of trace at most one and A = SA an approximate
member of the algebra with mean M. The excess of the rank of the
algebra cutoff over S costs the square of the approximation error.
The deficiency uses only one linear trace error against S.
-/
namespace MIPStar.Connes.LiftCut

open Matrix AltPort Crown Terminal
open Move (Small)
open Spare (Recovered)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n d h : ℕ}

variable {S A M P B : CMatrix m} {u : ℝ}

theorem corner (r : ℕ) (hs : IsStarProjection S) (hp : IsStarProjection P) :
    rectHSNorm r ((1-S)*P)^2 = matrixTraceReal r P - matrixTraceReal r (P*S) := by
  rw [←matrixTraceReal_gram,conjTranspose_mul,hp.isSelfAdjoint.isHermitian.eq,
    hs.one_sub.isSelfAdjoint.isHermitian.eq,←Matrix.mul_assoc,Matrix.mul_assoc P,
    hs.one_sub.isIdempotentElem.eq,matrixTraceReal_projection_sandwich r hp,
    Matrix.mul_sub,Matrix.mul_one,matrixTraceReal_sub]

end
end MIPStar.Connes.LiftCut
