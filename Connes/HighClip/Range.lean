module

public import Connes.HighClip.Saturate

@[expose] public section
/-! A large isometric input space gives a large final projection.
The column modulus equals one on this entire final projection. -/
namespace MIPStar.Connes.HighClip
open Matrix ThomGame.Analysis
open LiftCut (radius radius_nonneg cancel pair)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {m n d : ℕ} {L : Matrix (Fin n) (Fin m) ℂ} {X : Matrix (Fin m) (Fin d) ℂ}
variable {R : CMatrix d} {A M P S : CMatrix n} {u : ℝ}

theorem source (hi : Lᴴ*L = 1) (hp : IsStarProjection R) (hr : matrixRectAbs X*R = R) :
    (L*(X*R))ᴴ * (L*(X*R)) = R := by
  rw [conjTranspose_mul,Matrix.mul_assoc,cancel hi,conjTranspose_mul,
    Matrix.mul_assoc,hp.isSelfAdjoint.isHermitian.eq,←Matrix.mul_assoc Xᴴ,
    ←matrixRectAbs_mul_self,Matrix.mul_assoc,hr,hr,hp.isIdempotentElem.eq]

theorem image (hi : Lᴴ*L = 1) (hr : matrixRectAbs X*R = R) :
    radius L X * (L*(X*R)) = L*(X*R) := by
  rw [radius,Matrix.mul_assoc,cancel hi,Matrix.mul_assoc,←Matrix.mul_assoc (matrixRectAbs _),
    matrixRectAbs_intertwine,Matrix.mul_assoc,hr]

theorem supported (hi : Lᴴ*L = 1) (hr : matrixRectAbs X*R = R) :
    L*(X*R)*(L*(X*R))ᴴ * radius L X = L*(X*R)*(L*(X*R))ᴴ := by
  have h := congrArg Matrix.conjTranspose (image hi hr)
  rw [conjTranspose_mul,(radius_nonneg L X).isSelfAdjoint.isHermitian.eq] at h
  rw [Matrix.mul_assoc,h]

theorem lower (r : ℕ) (hs : IsStarProjection S) (hp : IsStarProjection P)
    (ht : matrixTraceReal r S ≤ 1) (ha : S*A=S)
    (hu : 0 < u) (he : rectHSNorm r (A-M) ≤ u) (hl : 1-P ≤ (16:ℝ) • (1-M)) :
    matrixTraceReal r S - matrixTraceReal r P ≤ 16*u := by
  have l := matrixTraceReal_projection_mul_mono r hp hs.le_one
  rw [Matrix.mul_one,matrixTraceReal_mul_comm] at l
  have ht' := matrixTraceReal_projection_mul_mono r hs hl
  rw [mul_smul_comm,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,
    matrixTraceReal_sub,matrixTraceReal_real_smul,matrixTraceReal_sub] at ht'
  have h := pair r hs ht hu he
  rw [Matrix.mul_sub,ha,matrixTraceReal_sub] at h
  linarith only [l,h,ht']

theorem locate_rank [NeZero d] (hi : Lᴴ*L = 1) (hp : IsStarProjection P)
    (hR : IsStarProjection R) (hr : matrixRectAbs X*R = R)
    (hu : 0 < u) (he : rectHSNorm d (radius L X-M) ≤ u)
    (hl : 1-P ≤ (16:ℝ) • (1-M)) :
    matrixTraceReal d R - matrixTraceReal d P ≤ 16*u := by
  have h := source hi hR hr
  have hv : IsStarProjection ((L*(X*R))ᴴ * (L*(X*R))) := h.symm ▸ hR
  have ht : matrixTraceReal d (L*(X*R)*(L*(X*R))ᴴ) = matrixTraceReal d R := by
    rw [matrixTraceReal_mul_comm,h]
  have hm := (matrixTraceReal_mono d hR.le_one).trans_eq (Move.trace_one d)
  rw [←ht]
  exact lower d (matrixPartialIsometry_final_projection hv) hp (ht.trans_le hm)
    (supported hi hr) hu he hl

end
end MIPStar.Connes.HighClip
