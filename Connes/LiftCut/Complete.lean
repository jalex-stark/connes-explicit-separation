module

public import Connes.LiftCut.Support

@[expose] public section
/-!
# One-sided polar completion

The initial subspace can use the spare coordinates, as in Move.Complete.
The distance is measured to P Y, so throwing away Y outside P is free.
-/
namespace MIPStar.Connes.LiftCut

open Matrix ThomGame.Analysis Crown Terminal
open Spare (Recovered)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n d h : ℕ}

theorem complete (r : ℕ) {Y : Matrix (Fin m) (Fin n) ℂ}
    (hy : IsStarProjection (Yᴴ*Y)) {P : CMatrix m} (hp : IsStarProjection P)
    (hr : P.rank ≤ n) :
    ∃ Z : Matrix (Fin m) (Fin n) ℂ, IsStarProjection (Zᴴ*Z) ∧ Z*Zᴴ = P ∧
      rectHSNorm r (Z-P*Y) ≤ rectHSNorm r ((1-Y*Yᴴ)*P) := by
  have heX : P * (P * Y) = P * Y := by rw [← Matrix.mul_assoc,hp.isIdempotentElem.eq]
  obtain ⟨Q,hq,hqr,hX⟩ := Move.extend_initial _ hp heX hr
  obtain ⟨Z,hzi,hzf,hZX⟩ := exists_matrixPolar_completion hq hp hqr hX heX
  have hz : IsStarProjection (Zᴴ * Z) := hzi.symm ▸ hq
  have ht := matrixTraceReal_mono r (matrixRectAbs_ge_gram_of_gram_le_one
    ((matrixProjection_compression_gram_le hp Y).trans hy.le_one))
  have hh : matrixTraceReal r ((P*Y)ᴴ*(P*Y)) = matrixTraceReal r (P*(Y*Yᴴ)) := by
    rw [matrixProjection_compression_gram hp,Matrix.mul_assoc,matrixTraceReal_mul_comm r Yᴴ,Matrix.mul_assoc]
  refine ⟨Z,hz,hzf,le_of_sq_le_sq ?_ (rectHSNorm_nonneg _ _)⟩
  rw [rectHSNorm_sub_sq,matrixTraceReal_mul_comm r Zᴴ Z,hzf,hZX,
    corner r (matrixPartialIsometry_final_projection hy) hp]
  linarith only [ht,hh]

end
end MIPStar.Connes.LiftCut
