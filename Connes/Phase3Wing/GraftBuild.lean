import Connes.Phase3Wing.GraftTurn

/-! For each face use the corresponding compression of the second
answer or its complement. Charge each of the two mirrors once. -/
namespace MIPStar.Connes.Phase3Wing.Graft
open Matrix AltPort Square Trit Clip Cross
open scoped MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 32768
variable {d k : ℕ} {T : Rect d k} {a b δ : ℝ}
  {P Q : M d} {A B : M k}

theorem budget (p : IsStarProjection P) (q : IsStarProjection Q)
    (u : IsStarProjection A) (v : IsStarProjection B)
    (f : Square.Close a (P*T) (T*A)) (g : Square.Close b (Q*T) (T*B))
    (h : Near T A B δ) :
    size (P*Q*P*T*(1-B)) ≤ a+b+108*δ := by
  have i := ((f.lproj q).lproj p).rproj v.one_sub
  have j := ((g.rproj u).lproj p).rproj v.one_sub
  have k := ((Square.Close.symm h).lproj p).rproj v.one_sub
  simp only [← Matrix.mul_assoc] at i j k
  have t := (i.trans j).trans k
  rw [Matrix.mul_assoc _ B (1-B),show B*(1-B) = 0 by
    rw [mul_sub,mul_one,v.isIdempotentElem.eq,sub_self],Matrix.mul_zero] at t
  exact Wire.of_zero t

theorem build (n : 0 ≤ δ) (p : IsStarProjection P) (q : IsStarProjection Q)
    (u : IsStarProjection A) (v : IsStarProjection B)
    (f : Square.Close a (P*T) (T*A)) (g : Square.Close b (Q*T) (T*B))
    (e : Near T A B δ) :
    ∃ z, Meet T z A B (2*(a+b+108*δ)) ∧ Square.Close a (active z*T) (T*A) := by
  let H : M d := P*Q*P
  have h : IsHermitian H :=
    (matrixProjection_compression_bounds p q).1.isSelfAdjoint.isHermitian
  have t := matrixHalfProjection_isStarProjection H
  have r := matrixHalfProjection_compression_le p q
  obtain ⟨x,y⟩ := cut_squares h
  refine ⟨trit t p r,⟨?_,?_,?_⟩,?_⟩
  · rw [trit_act]
    have na : 0 ≤ a := (rectHSNorm_nonneg _ _).trans f
    have nb : 0 ≤ b := (rectHSNorm_nonneg _ _).trans g
    exact f.mono (by linarith)
  · have w := budget p q u v f g e
    rw [trit_zero,Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ T (1-B)] at w
    exact (cut_norm t h x _).trans (mul_le_mul_of_nonneg_left w (by norm_num))
  · have w := budget p q.one_sub u v.one_sub f (Trit.compl g) e.swap
    rw [sub_sub_cancel] at w
    have z : IsHermitian (1-H) := by
      rw [IsHermitian,conjTranspose_sub,conjTranspose_one,h.eq]
    have u : (1-H)*(P*(T*B)) = P*(1-Q)*P*T*B := by
      have w : (1-H)*P = P*(1-Q)*P := by
        rw [Matrix.sub_mul,Matrix.one_mul,show H = P*Q*P from rfl,
          Matrix.mul_assoc (P*Q) P P,p.isIdempotentElem.eq,Matrix.mul_sub,
          Matrix.mul_one,Matrix.sub_mul,p.isIdempotentElem.eq]
      rw [← Matrix.mul_assoc,w,← Matrix.mul_assoc]
    rw [trit_one,Matrix.mul_assoc,Matrix.mul_assoc]
    apply (cut_norm t.one_sub z y _).trans
    rw [u]
    exact mul_le_mul_of_nonneg_left w (by norm_num)
  · rw [trit_act]
    exact f

#print axioms build
end
end MIPStar.Connes.Phase3Wing.Graft
