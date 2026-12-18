module

public import Connes.SquareRays

@[expose] public section
/-! LINEAR §2. Link orientation copies using a common endpoint or an
identity test. Transport the representative on Alice's side by comparing
its actions to Bob's oriented mirrors. -/
namespace MIPStar.Connes.Square.Trial

open Win
noncomputable section
variable {n m d k : ℕ} {ε a η : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y w : Fin m} {i j l r : I} {f : Bool} {V : U d}

variable (s : Trial c T ε)

/-- The candidate V for a name is read against this oriented Bob mirror. -/
def Reads (a : ℝ) (y : Fin m) (i j : I) (V : U d) := Step a s.Z s.Z V (s.mirror y i j)

/-- Uniform-cost reading of this particular occurrence. -/
def Hit (η : ℝ) (x : Fin n) (y : Fin m) (i j : I) (f : Bool) :=
  s.Reads η y i j (s.ray x i j f)

/-- A gate path of length zero or one carrying the identity label. -/
def Blank (η : ℝ) (x : Fin n) (i j : I) :=
  AtVec s.Z (2*η) (s.ray x i j false) 1

variable {s}

theorem Reads.mono (h : s.Reads a y i j V) (k : a ≤ η) : s.Reads η y i j V := Step.mono h k

theorem Reads.inv (h : s.Reads a y i j V) : s.Reads a y j i V⁻¹ := by
  have k := Step.inv h
  rw [mirror_inv] at k
  exact k

theorem Hit.flip (h : s.Hit η x y i j f) : s.Hit η x y j i f := by
  have k := Reads.inv h
  rw [ray_inv] at k
  exact k

theorem Exchange.hit (p : s.Exchange a y i j) (u : c.Edge x y i j f)
    (h : a+64*ε ≤ η) : s.Hit η x y i j f := (p.ray_step u).mono h

theorem blank_same (s : Trial c T ε) (p : 0 ≤ η) (x : Fin n) (i : I) :
    s.Blank η x i i := by
  rw [Blank,ray_cycle]
  exact (AtVec.refl _ _).mono (by linarith)

theorem blank {z : J} (s : Trial c T ε) (p : 104*ε ≤ η)
    (u : c.Edge x (c.Y z) i j false) : s.Blank η x i j := by
  have h := u.sum
  rw [c.colorY] at h
  exact (((s.start _ _ _).ray_step u).same (s.identity_mirror z h)).mono (by
    linarith only [p,s.pos])

theorem Hit.link (_u : s.Hit η x y i j f) (v : s.Hit η x w l r f)
    (left : s.Blank η x i l) (right : s.Blank η x r j) :
    AtVec s.Z (6*η) (s.ray x i j f) (s.ray x l r f) := by
  have h := AtVec.left right (s.ray x i r f)
  have k := AtVec.right left (show Step η _ _ _ _ from v)
  rw [ray_chain, Bool.xor_false,mul_one] at h
  rw [ray_chain, Bool.false_xor,one_mul] at k
  exact (h.trans k).mono (by linarith)

theorem Reads.across (h : s.Reads a y i j V) (u : s.Hit η x y i j f)
    (v : s.Hit η x w l r f) (left : s.Blank η x i l) (right : s.Blank η x r j) :
    s.Reads (a+8*η) w l r V := by
  have p := Step.same h u
  have t := (p.trans (u.link v left right)).to_step v
  exact t.mono (by linarith)

#print axioms blank
#print axioms Reads.across

end
end MIPStar.Connes.Square.Trial
