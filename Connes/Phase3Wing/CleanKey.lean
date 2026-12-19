import Connes.Phase3Wing.Guide

/-! Keep the primary comparison from the unrounded projection. -/
namespace MIPStar.Connes.Phase3Wing.Refine
open Matrix AltPort Square Trit Clip Cross
open scoped MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
variable {d k w l : ℕ} {T : Rect d k} {δ η : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {s : Scheme l w}
  {A B : M k}
theorem build (n : 0 ≤ δ) (u : IsStarProjection A) (v : IsStarProjection B)
    (a : Copy T A δ) (b : Copy T B δ) (g : Near T A B δ) :
    ∃ z, Meet T z A B (536*δ) ∧ Square.Close (40*δ) (active z*T) (T*A) := by
  obtain ⟨P,p,a⟩ := a
  obtain ⟨Q,q,b⟩ := b
  let H : M d := P*Q*P
  have h : IsHermitian H :=
    (matrixProjection_compression_bounds p q).1.isSelfAdjoint.isHermitian
  have s := Clip.sandwich p q u v a b g
  have t := matrixHalfProjection_isStarProjection H
  have f := matrixHalfProjection_compression_le p q
  obtain ⟨x,y⟩ := cut_squares h
  refine ⟨trit t p f,⟨?_,?_,?_⟩,?_⟩
  · rw [trit_act]
    exact a.mono (by linarith)
  · have j := s.rproj v.one_sub
    rw [Matrix.mul_assoc _ T (1-B),Matrix.mul_assoc _ B (1-B),show B*(1-B) = 0 by
      rw [mul_sub,mul_one,v.isIdempotentElem.eq,sub_self],Matrix.mul_zero] at j
    rw [trit_zero,Matrix.mul_assoc]
    exact (cut_norm t h x _).trans ((mul_le_mul_of_nonneg_left (Wire.of_zero j)
      (show (0:ℝ) ≤ 2 by norm_num)).trans (by linarith))
  · have i := a.rproj v
    have j := s.rproj v
    rw [Matrix.mul_assoc _ B B,v.isIdempotentElem.eq] at j
    have l := i.trans j.symm
    have r : H*P = H := by rw [show H = P*Q*P from rfl,mul_assoc _ P P,p.isIdempotentElem.eq]
    have w : size ((1-H)*(P*(T*B))) ≤ 40*δ+228*δ := by
      rw [Matrix.sub_mul,Matrix.one_mul,← Matrix.mul_assoc H P,r]
      simp only [← Matrix.mul_assoc]
      exact l
    have z : IsHermitian (1-H) := by
      rw [IsHermitian,conjTranspose_sub,conjTranspose_one,h.eq]
    rw [trit_one,Matrix.mul_assoc,Matrix.mul_assoc]
    exact (cut_norm t.one_sub z y _).trans ((mul_le_mul_of_nonneg_left w
      (show (0:ℝ) ≤ 2 by norm_num)).trans (by linarith))
  · rw [trit_act]
    exact a

theorem slot (g : Registers T Q δ) {a b c : Pin w} (t : AtVec T η (g.u a * g.u b) (g.u c)) :
    Square.Close (η/2+160*δ) (T*read Q a*read Q b) (T*read Q a*read Q c) := by
  have v := t.left (g.u a)
  rw [← mul_assoc,Registers.involution,one_mul] at v
  rw [AtVec,L_mul] at t v
  have j := t.add v
  simp only [Registers.u,sign_L,Matrix.mul_sub,Matrix.mul_add] at j
  have w : Square.Close (η+η)
      ((g.left a*(g.left b*T)+g.left a*(g.left b*T))+
       (g.left a*(g.left b*T)+g.left a*(g.left b*T)))
      ((g.left a*(g.left c*T)+g.left a*(g.left c*T))+
       (g.left a*(g.left c*T)+g.left a*(g.left c*T))) := by
    rw [Square.Close] at j ⊢
    convert j using 2
    abel
  have k := (rectHSNorm_nonneg _ _).trans t
  have z := doubled (doubled w (b := η) (by linarith)) (b := η/2) (by linarith)
  exact ((active_product (g.left_proj a) (Clip.proj Q b) (g.agree b)
    (g.agree a)).symm.trans z).trans
    (active_product (g.left_proj a) (Clip.proj Q c) (g.agree c) (g.agree a)) |>.mono
      (by linarith)

#print axioms build
#print axioms slot
end
end MIPStar.Connes.Phase3Wing.Refine
