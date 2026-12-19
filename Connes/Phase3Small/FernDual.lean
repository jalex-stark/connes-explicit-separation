import Connes.Phase3Small.FernPolar

/-! Bound one corner by conditional agreement. The reflection moving
the first sign lets us restrict this bound to its negative branch. -/
namespace MIPStar.Connes.Phase3Small.Fern
open Square Matrix AltPort
open Phase3Gap (complement)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b c : ℝ} {S : M d} {B : M k} {W : U k}
  (p q : Meter Bool d)
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

theorem corner (s : IsStarProjection S)
    (f : Step a T T (Clip.reflect (p.proj true)) W)
    (g : Square.Close b (q.P true*T) (T*B))
    (h : Square.Close c (S*(p.P true*T)) (p.P true*T*B)) :
    size (p.P true*q.P true*p.P false*T) ≤ a/2+b+c := by
  let X := p.P true*q.P true-S*p.P true
  let U := (Clip.reflect (p.proj true)).val
  have u : size (X*T) ≤ b+c := by
    have t := g.lproj (p.proj true)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at t
    rw [← Matrix.mul_assoc] at h
    rw [show X*T = p.P true*q.P true*T-S*p.P true*T from Matrix.sub_mul _ _ _]
    exact t.trans h.symm
  have r : size (X*(U*T-T*W.val)) ≤ a := by
    let Y := U*T-T*W.val
    have v : size Y ≤ a := f
    let A := Clip.reflect s
    let C := Clip.reflect (q.proj true)
    have h : X*Y + X*Y = A.val*(p.P true*Y)-p.P true*(C.val*Y) := by
      simp only [X,A,C,Clip.reflect,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,
        Matrix.mul_one,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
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
  have j : size (X*(U*T)) ≤ b+c+a := by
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

theorem comm_bound (s : IsStarProjection S) (v : IsStarProjection B)
    (f : Step a T T (Clip.reflect (p.proj true)) W)
    (g : Square.Close b (q.P true*T) (T*B))
    (h : Square.Close c (S*(p.P true*T)) (p.P true*T*B)) :
    size (q.P true*p.P true*T-p.P true*q.P true*T)^2 ≤ ((a/2+b+c)+a/2+b)^2+(a/2+b+c)^2 := by
  have x := corner p q s f g h
  have y := other p q v f g x
  rw [Phase3Small.Sweep.split]
  exact add_le_add (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) y 2)
    (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) x 2)

#print axioms corner
#print axioms comm_bound
end
end MIPStar.Connes.Phase3Small.Fern
