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

def Rep (s : Attempt c T ε) (η : ℝ) (a : ℕ) (y : Fin m) (i j : I) (V : U d) :=
  s.Reads (a*η) y i j V

theorem Rep.reverse (u : s.Rep η a y i j V) : s.Rep η a y j i V⁻¹ :=
  Reads.inv u

section
variable {n m d k a b t : ℕ} {ε : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y w : Fin m} {i j l r : I} {f : Bool} {V : U d}
  {s : Attempt c T ε}

end

end
end MIPStar.Connes.Square.Attempt
