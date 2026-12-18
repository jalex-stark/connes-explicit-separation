module

public import Connes.SquareWords

@[expose] public section
/-! LINEAR §2. Integer bookkeeping for a directed proof. Each endpoint
may use a different path, with its actual established cost. -/
namespace MIPStar.Connes.Square.Trial

open Win
noncomputable section
variable {n m d k a b t : ℕ} {ε η : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y w z : Fin m} {i j l r : I} {f h p q : Bool}
  {s : Trial c T ε} {V : U d}

def Cross (s : Trial c T ε) (a : ℕ) (y : Fin m) (i j : I) :=
  s.Exchange (a*ε) y i j

def Aim (s : Trial c T ε) (a : ℕ) (y : Fin m) (i j : I) :=
  s.Direction (a*ε+8*ε) y i j

theorem first (s : Trial c T ε) (v : J) (i j : I) : s.Cross 40 (c.Y v) i j := by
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

theorem empty_path (s : Trial c T ε) (t : ℕ) (x : Fin n) (i : I) :
    s.Blank (t*ε) x i i := s.blank_same (mul_nonneg (Nat.cast_nonneg _) s.pos) x i

theorem unit_path (s : Trial c T ε) {z : J} (e : c.Edge x (c.Y z) i j false)
    (p : 104 ≤ t) : s.Blank (t*ε) x i j :=
  s.blank (mul_le_mul_of_nonneg_right (by exact_mod_cast p) s.pos) e

/-- A representative connected by a chain of tested gate links. -/
def Rep (s : Trial c T ε) (η : ℝ) (a : ℕ) (y : Fin m) (i j : I) (V : U d) :=
  s.Reads (a*η) y i j V

theorem Hit.seed (u : s.Hit η x y i j f) : s.Rep η 1 y i j (s.ray x i j f) := by
  rw [Rep,Nat.cast_one,one_mul]
  exact u

theorem Rep.next (d : s.Rep η a y i j V) (u : s.Hit η x y i j f)
    (v : s.Hit η x w l r f) (left : s.Blank η x i l) (right : s.Blank η x r j) :
    s.Rep η (a+8) w l r V := by
  rw [Rep,Nat.cast_add,Nat.cast_ofNat,add_mul]
  exact Reads.across d u v left right

theorem Rep.finish (d : s.Rep η a y i j V) (p : a ≤ 128) (e : 0 ≤ η) :
    s.Reads (128*η) y i j V :=
  Reads.mono d (mul_le_mul_of_nonneg_right (by exact_mod_cast p) e)

#print axioms via_two
#print axioms joint
#print axioms Rep.next

end
end MIPStar.Connes.Square.Trial
