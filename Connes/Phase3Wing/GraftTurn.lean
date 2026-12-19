import Connes.Phase3Wing.Bisect
import Connes.ClipRecipe

/-! Each orientation of the off-diagonal commutator is bounded
by the original mirror cost, since the two orientations have equal norm. -/
namespace MIPStar.Connes.Phase3Wing.Graft
open AltPort Square Matrix Trit Clip
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b e δ : ℝ}
  {P Q : M d} {A B : M k}
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

theorem transfer (p : IsStarProjection P) (u : IsStarProjection A)
    (h : Square.Close a (P*T) (T*A)) :
    Square.Close (Real.sqrt 2*a) (matrixRectAbs T*A) (A*matrixRectAbs T) := by
  have v := Cut.weighted_comm Tᴴ (reflect u) (reflect p)
  rw [conjTranspose_conjTranspose] at v
  let D := matrixRectAbs T
  have l : D*(reflect u).val-(reflect u).val*D = (A*D-D*A)+(A*D-D*A) := by
    simp only [reflect,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_add,Matrix.add_mul]
    abel
  have r : (reflect u).val*Tᴴ-Tᴴ*(reflect p).val =
      (Tᴴ*P-A*Tᴴ)+(Tᴴ*P-A*Tᴴ) := by
    simp only [reflect,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_add,Matrix.add_mul]
    abel
  change size (D*(reflect u).val-(reflect u).val*D) ≤
    Real.sqrt 2 * size ((reflect u).val*Tᴴ-Tᴴ*(reflect p).val) at v
  rw [l,r,twice,twice] at v
  have h' : size (Tᴴ*P-A*Tᴴ) ≤ a := (adjoint h p u).symm
  have t := v.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 2)) (Real.sqrt_nonneg _))
  apply Square.Close.symm
  change size (A*D-D*A) ≤ _
  linarith only [t]

theorem one_corner {D : M k} (p : IsStarProjection A) (v : IsStarProjection B)
    (h : IsHermitian D) (g : Square.Close (Real.sqrt 2*b) (D*B) (B*D))
    (n : 0 ≤ b) :
    Square.Close b ((1-A)*(D*B)*A) ((1-A)*(B*D)*A) := by
  let X := D*B-B*D
  have r : Xᴴ = -X := by
    rw [show X = D*B-B*D from rfl,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
      h.eq,v.isSelfAdjoint.isHermitian.eq,neg_sub]
  have m : size ((1-A)*X*A) = size (A*X*(1-A)) := by
    rw [size,← rectHSNorm_conjTranspose,conjTranspose_mul,conjTranspose_mul,r,
      p.isSelfAdjoint.isHermitian.eq,p.one_sub.isSelfAdjoint.isHermitian.eq,
      Matrix.neg_mul,Matrix.mul_neg,← Matrix.mul_assoc]
    exact size_neg _
  have proj (U V : M k) (u : IsStarProjection U) : size (U*X*V) ≤ size (X*V) := by
    have w := (Wire.at_zero (show size (X*V) ≤ size (X*V) from le_rfl)).lproj u
    rw [Matrix.mul_zero,← Matrix.mul_assoc] at w
    exact Wire.of_zero w
  have a := proj (1-A) A p.one_sub
  have c := proj A (1-A) p
  rw [← m] at c
  have z := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) g 2
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at z
  change size X^2 ≤ 2*b^2 at z
  rw [Balance.pieces p X] at z
  rw [Square.Close,← Matrix.sub_mul,← Matrix.mul_sub]
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) n).mp
  linarith only [z,pow_le_pow_left₀ (rectHSNorm_nonneg _ _) a 2,
    pow_le_pow_left₀ (rectHSNorm_nonneg _ _) c 2]

theorem turn (p : IsStarProjection P) (q : IsStarProjection Q)
    (u : IsStarProjection A) (v : IsStarProjection B)
    (h : Square.Close a (P*T) (T*A)) (g : Square.Close b (Q*T) (T*B))
    (w : size (T*A*B*(1-A)) ≤ e) :
    size (T*(1-A)*B*A) ≤ e+4*a+b := by
  let D := matrixRectAbs T
  have i := ((through_abs_other p u h).rproj v).rproj u
  have j := one_corner u v (matrixRectAbs_isHermitian T) (transfer q v g)
    ((rectHSNorm_nonneg _ _).trans g)
  have k := ((through_abs p u h).lproj v).lproj u.one_sub
  simp only [Matrix.mul_assoc] at i j k
  have r := (i.trans j).trans k
  have f : size ((1-A)*(B*(A*D))) = size (T*A*B*(1-A)) := by
    rw [size,← rectHSNorm_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_mul,(matrixRectAbs_isHermitian T).eq,u.isSelfAdjoint.isHermitian.eq,
      v.isSelfAdjoint.isHermitian.eq,u.one_sub.isSelfAdjoint.isHermitian.eq]
    simp only [Matrix.mul_assoc]
    exact keep_size _ _
  simp only [Matrix.mul_assoc] at w f ⊢
  rw [← keep_size]
  exact r.bound.trans ((add_le_add (f.le.trans w) le_rfl).trans (by linarith))

theorem near {X : Obs d} (h : Meet T X A B δ) (u : IsStarProjection A)
    (v : IsStarProjection B) (q : IsStarProjection Q)
    (g : Square.Close b (Q*T) (T*B)) :
    Square.Close (28*δ+b) (T*A*B) (T*B*A) := by
  have i := small_corner h u v
  have j := Graft.turn (active_proj X) q u v h.key g i
  rw [Square.Close,show T*A*B-T*B*A = T*A*B*(1-A)-T*(1-A)*B*A by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.sub_mul]
    abel]
  exact (size_sub_le _ _).trans ((add_le_add i j).trans (by linarith only))

#print axioms turn
#print axioms near
end
end MIPStar.Connes.Phase3Wing.Graft
