import Connes.FocusLinks
import Deprecated.Connes.FocusRays

/-! Declarations formerly in `Connes.FocusLinks` that no main theorem uses. -/

/-! FOCUS §3. Links and two directions of exchange.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Square.Attempt
open Matrix AltPort Win Finset
noncomputable section
variable {n m d k a b t : ℕ} {ε η : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y w z : Fin m} {i j l r : I} {f h p q : Bool}
  {s : Attempt c T ε} {V : U d}

theorem Cross.hit (u : s.Cross a y i j) (e : c.Edge x y i j f) (p : a+64 ≤ t) :
    s.Hit (t*ε) x y i j f := by
  apply Exchange.hit u e
  simpa only [Nat.cast_add,Nat.cast_ofNat,add_mul] using
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p : ((a+64 : ℕ) : ℝ) ≤ t) s.pos

section
variable {n m d k a b t : ℕ} {ε : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y w : Fin m} {i j l r : I} {f : Bool} {V : U d}
  {s : Attempt c T ε}

def Clear (s : Attempt c T ε) (x : Fin n) (i j : I) :=
  AtVec s.Z (200*ε) (s.ray x i j false) 1

theorem clear (s : Attempt c T ε) {z : J} (u : c.Edge x (c.Y z) i j false) :
    s.Clear x i j := by
  have h := u.sum
  rw [c.colorY] at h
  exact (((s.start _ _ _).ray_step u).same (s.identity_mirror z h)).mono (by linarith)

theorem Rep.right (h : s.Rep ε t y i j V) (u : s.Hit (a*ε) x y i j f)
    (v : s.Hit (b*ε) x w i r f) (blank : s.Clear x r j) :
    s.Rep ε (t+a+200+b) w i r V := by
  have k := AtVec.left blank (s.ray x i r f)
  rw [ray_chain,Bool.xor_false,mul_one] at k
  have z := ((Step.same h u).trans k).to_step v
  apply z.mono
  push_cast
  linarith

theorem Rep.left (h : s.Rep ε t y i j V) (u : s.Hit (a*ε) x y i j f)
    (v : s.Hit (b*ε) x w l j f) (blank : s.Clear x l i) :
    s.Rep ε (t+a+200+b) w l j V := by
  have z := (h.reverse.right u.flip v.flip blank).reverse
  rwa [inv_inv] at z

theorem Rep.both (h : s.Rep ε t y i j V) (u : s.Hit (a*ε) x y i j f)
    (v : s.Hit (b*ε) x w l r f) (one : s.Clear x i l) (two : s.Clear x r j) :
    s.Rep ε (t+a+400+3*b) w l r V := by
  have g := AtVec.left two (s.ray x i r f)
  have k := AtVec.right one (show Step (b*ε) _ _ _ _ from v)
  rw [ray_chain,Bool.xor_false,mul_one] at g
  rw [ray_chain,Bool.false_xor,one_mul] at k
  have z := (((Step.same h u).trans g).trans k).to_step v
  apply z.mono
  push_cast
  linarith

#print axioms Rep.right
#print axioms Rep.left
#print axioms Rep.both
end

end
end MIPStar.Connes.Square.Attempt
