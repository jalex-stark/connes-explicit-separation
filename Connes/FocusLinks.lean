import Connes.FocusRays

/-! FOCUS §3. Links and two directions of exchange.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Square.Attempt
open Matrix AltPort Win Finset
noncomputable section
variable {n m d k a b t : ℕ} {ε η : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y w z : Fin m} {i j l r : I} {f h p q : Bool}
  {s : Attempt c T ε} {V : U d}

def Cross (s : Attempt c T ε) (a : ℕ) (y : Fin m) (i j : I) :=
  s.Exchange (a*ε) y i j

def Aim (s : Attempt c T ε) (a : ℕ) (y : Fin m) (i j : I) :=
  s.Direction (a*ε+8*ε) y i j

theorem first (s : Attempt c T ε) (v : J) (i j : I) : s.Cross 40 (c.Y v) i j := by
  simpa only [Cross,Nat.cast_ofNat] using s.start v i j

theorem Cross.flip (u : s.Cross a y i j) : s.Cross a y j i := Exchange.flip u

theorem via_one (il : i ≠ l) (u : c.Edge x y i j f) (v : c.Edge x w l j h)
    (a₁ : s.Cross a z i l) (e : c.Edge x z i l p) :
    s.Aim a y i j := (Exchange.path a₁ e).diag il u v

theorem via_two {z' : Fin m} (il : i ≠ l) (u : c.Edge x y i j f) (v : c.Edge x w l j h)
    (a₁ : s.Cross a z i r) (e : c.Edge x z i r p)
    (a₂ : s.Cross b z' r l) (e' : c.Edge x z' r l q) :
    s.Aim (a+b) y i j := by
  rw [Aim,Nat.cast_add,add_mul]
  exact ((Exchange.path a₁ e).extend (Exchange.path a₂ e')).diag il u v

theorem joint (u : s.Aim a y i j) (v : s.Aim b y j i) :
    s.Cross (a+b+20) y i j := by
  intro x f e
  apply ((s.pair e).exchange e.ne u v).mono
  push_cast
  linarith

theorem Cross.hit (u : s.Cross a y i j) (e : c.Edge x y i j f) (p : a+64 ≤ t) :
    s.Hit (t*ε) x y i j f := by
  apply Exchange.hit u e
  simpa only [Nat.cast_add,Nat.cast_ofNat,add_mul] using
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p : ((a+64 : ℕ) : ℝ) ≤ t) s.pos

def Rep (s : Attempt c T ε) (η : ℝ) (a : ℕ) (y : Fin m) (i j : I) (V : U d) :=
  s.Reads (a*η) y i j V

theorem Rep.reverse (u : s.Rep η a y i j V) : s.Rep η a y j i V⁻¹ :=
  Reads.inv u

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
