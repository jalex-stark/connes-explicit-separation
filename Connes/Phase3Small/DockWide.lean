import Connes.Phase3Small.Dock

/-! Exchange the two corners using any unitary partner of the first
sign, including a product across two different columns. -/

namespace MIPStar.Connes.Phase3Small.Dock
open Phase3Small.Sweep
open Square Matrix AltPort
open Mux (Meter)
open Phase3Gap (split_norm complement)
open Fern (mirror_turn)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b c : ℝ} {S : M d} {W V : U k}
    (p q : Meter Bool d)

theorem other
    (f : Step a T T (Clip.reflect (p.proj true)) W) (g : Step b T T (Clip.reflect (q.proj true)) V)
    (z : size (p.P true*q.P true*p.P false*T) ≤ c) :
    size (p.P false*q.P true*p.P true*T) ≤ c+a/2+b/2 := by
  let D := matrixRectAbs Tᴴ
  let Z := p.P false*q.P true*p.P true
  have hd : Dᴴ = D := (matrixRectAbs_isHermitian _).eq
  have qa := correct p q D hd
  have qb : size (p.P false*(D*q.P true-q.P true*D)*p.P true) ≤ b/2 := by
    have t := mirror_turn q g
    let E := q.P true*D-D*q.P true
    have eq : size (q.P true*D*q.P false) = size (q.P false*D*q.P true) := by
      rw [← adj (q.P true*D*q.P false),conjTranspose_mul,conjTranspose_mul,
        q.ok.adj,q.ok.adj,hd,Matrix.mul_assoc]
    have mass : size E^2 = 2 * size (q.P false*D*q.P true)^2 := by
      unfold E
      rw [split_norm,Bool.not_true,eq]
      ring
    have ea : Eᴴ = -E := by
      unfold E
      rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,q.ok.adj,
          hd,neg_sub]
    have fi : size (p.P true*E*p.P false) = size (p.P false*E*p.P true) := by
      rw [← adj (p.P true*E*p.P false),conjTranspose_mul,conjTranspose_mul,
         p.ok.adj,p.ok.adj,ea,Matrix.neg_mul,Matrix.mul_neg,size_neg,Matrix.mul_assoc]
    rw [← Mux.mass p p E] at mass
    simp only [Fintype.sum_bool,fi] at mass
    rw [← neg_sub,Matrix.mul_neg,Matrix.neg_mul,size_neg]
    apply le_trans _ t
    exact (sq_le_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp (by
      linarith only [mass,sq_nonneg (size (p.P true*E*p.P true)),
        sq_nonneg (size (p.P false*E*p.P false))])
  have l : size (D*Z-Z*D) ≤ a/2+b/2 := by
    have s := Square.size_sub_le (D*Z-Z*D-p.P false*(D*q.P true-q.P true*D)*p.P true)
        (-(p.P false*(D*q.P true-q.P true*D)*p.P true))
    rw [sub_neg_eq_add,sub_add_cancel,size_neg] at s
    exact s.trans (add_le_add (qa.trans (mirror_turn p f)) qb)
  have h : size (D*Z) ≤ c := by
    rw [← adj (D*Z),conjTranspose_mul,hd]
    unfold Z
    rw [conjTranspose_mul,conjTranspose_mul,p.ok.adj,p.ok.adj,q.ok.adj,
      ← Matrix.mul_assoc,size,Cut.weighted_norm]
    exact z
  have r : size (Z*D) ≤ c+a/2+b/2 := by
    have w : Square.Close (a/2+b/2) (D*Z) (Z*D) := l
    exact w.symm.bound.trans (by linarith only [h])
  rw [size,Cut.weighted_norm] at r
  exact r

theorem corner (s : IsStarProjection S)
    (f : Step a T T (Clip.reflect (p.proj true)) W)
    (h : Square.Close c (p.P true*(q.P true*T)) (S*(p.P true*T))) :
    size (p.P true*q.P true*p.P false*T) ≤ a/2+c := by
  let X := p.P true*q.P true-S*p.P true
  let U := (Clip.reflect (p.proj true)).val
  have u : size (X*T) ≤ c := by
    unfold X
    rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc]
    exact h
  have r : size (X*(U*T-T*W.val)) ≤ a := by
    let Y := U*T-T*W.val
    have v : size Y ≤ a := f
    let A := Clip.reflect s
    let C := Clip.reflect (q.proj true)
    have h : X*Y + X*Y = A.val*(p.P true*Y)-p.P true*(C.val*Y) := by
      simp only [X,A,C,Clip.reflect,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,
        Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
      abel
    have i := Weft.restrict_factor v (p.proj true)
    have j : size (C.val*Y) ≤ a := by
      rw [size,rectHSNorm_unitary_mul]; exact v
    have l : size (A.val*(p.P true*Y)) ≤ a := by
      rw [size,rectHSNorm_unitary_mul]; exact i
    have z := (size_sub_le _ _).trans (add_le_add l (Weft.restrict_factor j (p.proj true)))
    rw [← h,Clip.twice] at z
    change size (X*Y) ≤ a
    linarith only [z]
  have j : size (X*(U*T)) ≤ c+a := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc X T] at r
    apply Square.Close.bound r |>.trans
    change size (_ * _) + _ ≤ _
    rw [size,rectHSNorm_mul_unitary]
    exact add_le_add_left u _
  have m : X*(p.P false*T) = p.P true*q.P true*p.P false*T := by
    unfold X
    rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc S,
      p.ok.orth true false (by decide), Matrix.mul_zero,sub_zero]
  have z : X*(p.P false*T) + X*(p.P false*T) = X*T + X*(U*T) := by
    have t : p.P false = 1-p.P true := complement p true
    simp only [t,U,Clip.reflect,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,
      Matrix.mul_add,Matrix.mul_sub]
    abel
  rw [m] at z
  have v := rectHSNorm_add_le 1 (X*T) (X*(U*T))
  change size (X*T+X*(U*T)) ≤ size (X*T)+size (X*(U*T)) at v
  rw [← z,Clip.twice] at v
  linarith only [u,j,v]

theorem comm_bound (s : IsStarProjection S)
    (f : Step a T T (Clip.reflect (p.proj true)) W)
    (g : Step b T T (Clip.reflect (q.proj true)) V)
    (h : Square.Close c (p.P true*(q.P true*T)) (S*(p.P true*T))) :
    size (q.P true*p.P true*T-p.P true*q.P true*T)^2 ≤ ((a/2+c)+a/2+b/2)^2+(a/2+c)^2 := by
  have x := corner p q s f h
  have y := other p q f g x
  rw [Phase3Small.Sweep.split]
  exact add_le_add (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) y 2)
    (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) x 2)

#print axioms corner
#print axioms comm_bound
end
end MIPStar.Connes.Phase3Small.Dock
