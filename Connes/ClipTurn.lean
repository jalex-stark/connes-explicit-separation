module

public import Connes.SquareRect
public import Connes.Cut.Common

@[expose] public section
/-! CLIP §2. Reverse a three-projection path in the rectangular
state without a square root loss. All we ask for are mirrors of
the two individual projections. -/
namespace MIPStar.Connes.Clip

open ThomGame.Analysis Square Matrix
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b e : ℝ}
  {P Q : M d} {A B : M k}

/-- The reflection in the negative eigenspace P. -/
def reflect (h : IsStarProjection P) : U d :=
  ⟨1-(P+P),by
    have hs := h.isSelfAdjoint.star_eq
    have hu : (1-(P+P))*(1-(P+P)) = 1 := by
      rw [sub_mul,one_mul,mul_sub,mul_one,add_mul,mul_add,h.isIdempotentElem.eq]
      abel
    constructor <;> simp only [star_sub,star_one,star_add,hs] <;> exact hu⟩

theorem twice (T : Rect d k) : size (T+T) = 2*size T := by
  rw [← two_smul ℂ T,size,size,rectHSNorm_smul,Complex.norm_ofNat]

theorem adjoint (h : Square.Close a (P*T) (T*A))
    (p : IsStarProjection P) (u : IsStarProjection A) :
    Square.Close a (A*Tᴴ) (Tᴴ*P) := by
  rw [Square.Close,size,← rectHSNorm_conjTranspose 1 (A*Tᴴ-Tᴴ*P),
    conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    u.isSelfAdjoint.isHermitian.eq,p.isSelfAdjoint.isHermitian.eq]
  exact h.symm

theorem through_abs (p : IsStarProjection P) (u : IsStarProjection A)
    (h : Square.Close a (P*T) (T*A)) :
    Square.Close (2*a) (matrixRectAbs T*A) (A*matrixRectAbs T) := by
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
  have t := v.trans (mul_le_mul_of_nonneg_right
    (show Real.sqrt 2 ≤ 2 by rw [Real.sqrt_le_iff]; norm_num)
    (mul_nonneg (by norm_num) (rectHSNorm_nonneg _ _)))
  apply Square.Close.symm
  change size (A*D-D*A) ≤ _
  linarith only [t,h']

theorem keep_size (T : Rect d k) (Z : M k) :
    size (matrixRectAbs T * Z) = size (T*Z) := by
  have h := Cut.weighted_norm Tᴴ Zᴴ
  rw [conjTranspose_conjTranspose] at h
  rw [size,size,← rectHSNorm_conjTranspose 1 (matrixRectAbs T * Z),
    ← rectHSNorm_conjTranspose 1 (T*Z),conjTranspose_mul,conjTranspose_mul,
    (matrixRectAbs_isHermitian T).eq,h]

theorem through_abs_other (p : IsStarProjection P) (u : IsStarProjection A)
    (h : Square.Close a (P*T) (T*A)) :
    Square.Close (2*a) (matrixRectAbs T*(1-A)) ((1-A)*matrixRectAbs T) := by
  have z := (through_abs p u h).neg
  rw [Square.Close,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,
    sub_sub_sub_cancel_left,← neg_sub_neg]
  exact z

/-- A bound on the corner A B (1−A) on T controls its transpose.
The proof never divides by a Schmidt coefficient. -/
theorem turn (p : IsStarProjection P) (q : IsStarProjection Q)
    (u : IsStarProjection A) (v : IsStarProjection B)
    (h : Square.Close a (P*T) (T*A)) (g : Square.Close b (Q*T) (T*B))
    (w : size (T*A*B*(1-A)) ≤ e) :
    size (T*(1-A)*B*A) ≤ e+4*a+2*b := by
  let D := matrixRectAbs T
  have i := ((through_abs_other p u h).rproj v).rproj u
  have j := ((through_abs q v g).lproj u.one_sub).rproj u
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

#print axioms through_abs
#print axioms turn

end
end MIPStar.Connes.Clip
