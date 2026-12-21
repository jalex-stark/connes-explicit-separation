import Connes.Phase3Small.DockDelivery

/-! Refine the rounding loss for a binary choice of two representatives.
The control error on the intended branch passes through an off-diagonal
corner of a projection. On the other branch the whole error lies in
the wrong control space, orthogonal to the first one. -/
namespace MIPStar.Connes.Phase3Wing.Knoll
open Square Matrix AltPort Phase3Small
open Mux (Meter)
open Dock (project round herm)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b c : ℝ} {B : M k}
    (p u v : Meter Bool d) (q : Meter Bool k)

theorem diff (X : Rect d k) : size (u.P true*X-X*q.P true) ≤ size X := by
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp
  rw [Phase3Gap.split_norm,Bool.not_true]
  have m := Mux.mass u q X
  simp only [Fintype.sum_bool] at m
  linarith only [m,sq_nonneg (size (u.P true*X*q.P true)),sq_nonneg (size (u.P false*X*q.P false))]

theorem cross (i : Bool) (X : Rect d k) :
    size (p.P i*(u.P true*(p.P (!i)*X))) ≤ size (p.P (!i)*X)/2 := by
  let U := Clip.reflect (u.proj true)
  have z : size (U.val*(p.P (!i)*X)) ≤ size (p.P (!i)*X) := by
    rw [size,rectHSNorm_unitary_mul]
  have h := Weft.restrict_factor z (p.proj i)
  let Y := p.P i*(u.P true*(p.P (!i)*X))
  have e : p.P i*(U.val*(p.P (!i)*X)) = -(Y+Y) := by
    simp only [Y,U,Clip.reflect, Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.add_mul,
      Matrix.mul_add]
    rw [← Matrix.mul_assoc (p.P i) (p.P (!i)),p.ok.orth _ _ (by cases i <;> decide),
      Matrix.zero_mul,zero_sub]
  rw [e,size_neg,Clip.twice] at h
  change size Y ≤ _
  linarith only [h]

theorem split (i : Bool) (X : Rect d k) :
    size X^2 = size (p.P i*X)^2 + size (p.P (!i)*X)^2 := by
  have m := Mux.mass p (Ivy.single k) X
  simp only [Fintype.sum_bool,Fintype.sum_unique,Ivy.single,Matrix.mul_one] at m
  cases i <;> simpa only [Bool.not_true,Bool.not_false,add_comm] using m.symm

theorem bound (i : Bool) (X : Rect d k)
    (e : size (p.P (!i)*X) ≤ a) (f : Square.Close b (u.P true*X) (X*q.P true)) :
    size (Dock.block p u v i*X-X*q.P true)^2 ≤ (a/2+b)^2 + a^2 := by
  let Z := Dock.block p u v i*X-X*q.P true
  have g : p.P i*Z = p.P i*(u.P true*X-X*q.P true) - p.P i*(u.P true*(p.P (!i)*X)) := by
    have z : p.P i * Dock.block p u v i = p.P i * u.P true * p.P i := by
      rw [Dock.block,Matrix.mul_add,← Matrix.mul_assoc (p.P i) _ (p.P i),
        ← Matrix.mul_assoc (p.P i) (p.P i),p.ok.idem,
        ← Matrix.mul_assoc (p.P i) _ (p.P (!i)),← Matrix.mul_assoc (p.P i) (p.P (!i)),
        p.ok.orth _ _ (by cases i <;> decide)]
      simp
    rw [show p.P i*Z = _ from Matrix.mul_sub _ _ _,← Matrix.mul_assoc (p.P i) (Dock.block _ _ _ _),
      z,Phase3Gap.complement p i]
    simp only [Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul]
    abel
  have j : p.P (!i)*Z = p.P (!i)*(v.P true*(p.P (!i)*X) - (p.P (!i)*X)*q.P true) := by
    have z : p.P (!i) * Dock.block p u v i = p.P (!i) * v.P true * p.P (!i) := by
      rw [Dock.block,Matrix.mul_add,← Matrix.mul_assoc (p.P (!i)) _ (p.P i),
        ← Matrix.mul_assoc (p.P (!i)) (p.P i),p.ok.orth _ _ (by cases i <;> decide),
        ← Matrix.mul_assoc (p.P (!i)) _ (p.P (!i)),← Matrix.mul_assoc (p.P (!i)) (p.P (!i)),
        p.ok.idem]
      simp
    rw [show p.P (!i)*Z = _ from Matrix.mul_sub _ _ _,← Matrix.mul_assoc (p.P (!i)) (Dock.block _ _ _ _),z]
    simp only [Matrix.mul_sub,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (p.P (!i)) (p.P (!i)),p.ok.idem]
  have a₁ : size (p.P i*Z) ≤ a/2+b := by
    rw [g]
    apply (size_sub_le _ _).trans
    have k := Weft.restrict_factor (show size (u.P true*X-X*q.P true) ≤ b from f) (p.proj i)
    linarith only [k,cross p u i X,e]
  have a₂ : size (p.P (!i)*Z) ≤ a := by
    rw [j]
    exact Weft.restrict_factor ((diff v q _).trans e) (p.proj (!i))
  rw [split p i]
  exact add_le_add (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) a₁ 2)
    (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) a₂ 2)

theorem combine (i : Bool) (a0 : IsStarProjection B)
    (r : B*q.P true=q.P true*B)
    (f : Square.Close a (p.P i*T) (T*B))
    (g : Square.Close b (u.P true*T) (T*q.P true))
    (hc : 0 ≤ c) (bill : 4*((a/2+b)^2+a^2) ≤ c^2) :
    Square.Close c ((project (Dock.block p u v i)).P true*(T*B)) (T*B*q.P true) := by
  have ei := f.rproj a0
  rw [Matrix.mul_assoc T,a0.isIdempotentElem.eq,Matrix.mul_assoc] at ei
  have j : size (p.P (!i)*(T*B)) ≤ a := by
    rw [Phase3Gap.complement p i, Matrix.sub_mul,Matrix.one_mul]
    exact ei.symm
  have y := g.rproj a0
  rw [Matrix.mul_assoc (u.P true),Matrix.mul_assoc T,← r,← Matrix.mul_assoc T] at y
  have z := bound p u v q i _ j y
  apply (round q (herm _ _ _ _) (a:=c/2) ?_).mono (by linarith)
  rw [Square.Close]
  exact (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity : 0 ≤ c/2)).mp
    (by linarith only [z,bill])

#print axioms combine
end
end MIPStar.Connes.Phase3Wing.Knoll
