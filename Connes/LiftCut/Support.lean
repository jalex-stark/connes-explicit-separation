module

public import Connes.LiftCut.Rect

@[expose] public section
/-!
# Rank and displacement from the support of the left modulus

Let S be a projection of trace at most one and A = SA an approximate
member of the algebra with mean M. The excess of the rank of the
algebra cutoff over S costs the square of the approximation error.
The deficiency uses only one linear trace error against S.
-/
namespace MIPStar.Connes.LiftCut

open Matrix ThomGame.Analysis Crown Terminal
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

theorem escape (r : ℕ) (hs : IsStarProjection S) (ha : S*A=A)
    (he : rectHSNorm r (A-M) ≤ u) (hb : matrixOpNorm B ≤ 1) (hp : (4:ℝ) • (M*B) = P) :
    rectHSNorm r ((1-S)*P) ≤ 4*u := by
  have hzero : (1-S)*A = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,ha,sub_self]
  have hx : (1-S)*P = (4:ℝ) • (((1-S)*(M-A))*B) := by
    rw [←hp, mul_smul_comm,←Matrix.mul_assoc,Matrix.mul_sub,hzero,sub_zero]
  have hs' : Move.Small (1-S) := Move.small_pi (by
    rw [hs.one_sub.isSelfAdjoint.isHermitian.eq,hs.one_sub.isIdempotentElem.eq]
    exact hs.one_sub)
  rw [hx,scale,abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply ((Move.small_op hb).right r).trans
  apply (hs'.left r).trans
  rwa [rectHSNorm_sub_comm]

theorem upper (r : ℕ) (hs : IsStarProjection S) (hp : IsStarProjection P)
    (ht : matrixTraceReal r S ≤ 1) (he : rectHSNorm r ((1-S)*P) ≤ 4*u) :
    matrixTraceReal r P ≤ 1 + (4*u)^2 := by
  have h := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) he 2
  have l := matrixTraceReal_projection_mul_mono r hs hp.le_one
  rw [Matrix.mul_one,matrixTraceReal_mul_comm] at l
  rw [corner r hs hp] at h
  linarith only [h,l,ht]

theorem lower (r : ℕ) (hs : IsStarProjection S) (hp : IsStarProjection P)
    (ht : matrixTraceReal r S ≤ 1) (ha : S*A=A)
    (hu : 0 < u) (he : rectHSNorm r (A-M) ≤ u) (hl : 1-P ≤ (4/3:ℝ) • (1-M)) :
    1 - matrixTraceReal r P ≤ 4/3 * (1 - matrixTraceReal r A + u) := by
  have l := matrixTraceReal_projection_mul_mono r hp hs.le_one
  rw [Matrix.mul_one,matrixTraceReal_mul_comm] at l
  have ht' := matrixTraceReal_projection_mul_mono r hs hl
  rw [mul_smul_comm,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,
    matrixTraceReal_sub,matrixTraceReal_real_smul,matrixTraceReal_sub] at ht'
  have h := pair r hs ht hu he
  rw [Matrix.mul_sub,ha,matrixTraceReal_sub] at h
  linarith only [l,h,ht,ht']

end
end MIPStar.Connes.LiftCut
