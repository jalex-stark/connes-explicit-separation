import Connes.Phase3Wing.Port
import Connes.EnergyBlocks

/-! Split a rectangular state into the two orthogonal eigenspaces of a
binary answer before rounding its Hermitian mirror. -/
namespace MIPStar.Connes.Phase3Wing.Balance
open Square AltPort Matrix Trit Clip
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d k : ℕ} {T : Rect d k} {P H : M d} {B : M k} {a : ℝ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

theorem pieces (b : IsStarProjection B) (X : Rect d k) :
    size X ^ 2 = size (X*B)^2 + size (X*(1-B))^2 := by
  have gram (V : M k) (v : IsStarProjection V) :
      size (X*V)^2 = (X*V*Xᴴ).trace.re := by
    rw [size,← rectHSNorm_conjTranspose,conjTranspose_mul,v.isSelfAdjoint.isHermitian.eq]
    change size (V*Xᴴ)^2 = _
    rw [Energy.gram,conjTranspose_mul,v.isSelfAdjoint.isHermitian.eq,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc V V,v.isIdempotentElem.eq,← Matrix.mul_assoc]
  rw [gram B b,gram _ b.one_sub,← Complex.add_re,← trace_add,← Matrix.add_mul,← Matrix.mul_add,
    add_sub_cancel,Matrix.mul_one,size,← rectHSNorm_conjTranspose]
  change size (Xᴴ)^2 = _
  rw [Energy.gram,conjTranspose_conjTranspose]

theorem bisect (h : IsHermitian H) (b : IsStarProjection B)
    (e : Square.Close a (H*T) (T*B)) :
    Square.Close (2*a) (matrixHalfProjection H*T) (T*B) := by
  obtain ⟨u,v⟩ := cut_squares h
  have p := matrixHalfProjection_isStarProjection H
  have yes (U : M d) :
      size ((U*T-T*B)*B) = size ((1-U)*(T*B)) := by
    rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,b.isIdempotentElem.eq,Matrix.sub_mul,
      Matrix.one_mul,← neg_sub (T*B),size_neg]
  have no (U : M d) :
      size ((U*T-T*B)*(1-B)) = size (U*(T*(1-B))) := by
    rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,show B*(1-B) = 0 by
      rw [mul_sub,mul_one,b.isIdempotentElem.eq,sub_self],Matrix.mul_zero,sub_zero]
  have n : 0 ≤ a := (rectHSNorm_nonneg _ _).trans e
  unfold Square.Close at e ⊢
  apply le_trans _ (mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 2 by norm_num))
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (mul_nonneg (by norm_num) (rectHSNorm_nonneg _ _))).mp
  rw [pieces b,mul_pow,pieces b (H*T-T*B),mul_add,yes,yes,no,no,← mul_pow,← mul_pow]
  exact add_le_add
    (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (cut_norm p.one_sub (show IsHermitian (1-H) by
      rw [IsHermitian,conjTranspose_sub,conjTranspose_one,h.eq]) v _) 2)
    (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (cut_norm p h u _) 2)

#print axioms pieces
#print axioms bisect
end
end MIPStar.Connes.Phase3Wing.Balance
