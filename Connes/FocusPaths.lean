import Connes.FocusAttempt

/-! FOCUS §3. Direction from one path.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Square
open Matrix AltPort Win Finset
noncomputable section
variable {n m d k : ℕ} {ε a b : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y : Fin m} {i j l : I} {f : Bool}
namespace Attempt
variable (s : Attempt c T ε)

/-- One side with one Bob correction, uniformly over gate occurrences. -/
def Exchange (a : ℝ) (y : Fin m) (i j : I) : Prop :=
  ∀ (x : Fin n) (f : Bool), c.Edge x y i j f →
    Step a (s.frame.atC i) (s.frame.atC j) (s.edge x i j f) (s.B y)

theorem edge_flip (x : Fin n) (i j : I) (f : Bool) :
    (s.edge x i j f)⁻¹ = s.edge x j i f := by
  rw [edge,edge,twist_inv,Obs.shift_inv,plus_flip]

theorem B_inv (y : Fin m) : (s.B y)⁻¹ = s.B y := Obs.row_inv _ _

theorem Exchange.mono {s : Attempt c T ε} (h : s.Exchange a y i j) (p : a ≤ b) :
    s.Exchange b y i j := fun x f r => (h x f r).mono p

theorem Exchange.flip {s : Attempt c T ε} (h : s.Exchange a y i j) :
    s.Exchange a y j i := by
  intro x f r
  have t := (h x f r.flip).inv
  rwa [edge_flip,B_inv] at t

/-- All six physical identity edges come from the three columns of the frame. -/
theorem start (r : J) (i j : I) : s.Exchange (40*ε) (c.Y r) i j := by
  intro x f h
  have m := s.pair h
  have t := h.ne
  obtain ⟨_,p,k,_⟩ := h
  rw [c.colorY] at k
  have u := s.frame.shift_step (plus i j) i
  rw [plus_flip (plus i j) i, plus_left, joins i j r p k,
    Sharp.B_move,Sharp.v,Obs.col_middle] at u
  have a := s.magic_pair r k
  rw [joins i j r p k] at a
  exact (m.copy a t u).mono (by linarith)

#print axioms start
end Attempt

namespace Attempt
variable {n m d k : ℕ} {ε a b : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y y' : Fin m} {i j l w : I} {f h : Bool}

variable (s : Attempt c T ε)

/-- Only the existence of a Bob correction is used along a known path. -/
def Path (a : ℝ) (x : Fin n) (i j : I) :=
  ∃ v : U k, Step a (s.frame.atC i) (s.frame.atC j) ((s.P x).shift (plus i j)) v

/-- Directional statement for use in a certificate. -/
def Direction (a : ℝ) (y : Fin m) (i j : I) := s.frame.diag i j (s.B y) ≤ a

variable {s}

theorem Exchange.path (p : s.Exchange a y i j) (e : c.Edge x y i j f) :
    s.Path a x i j := by
  have t := (p x f e).signed f
  rw [edge,twist_xor,Bool.xor_self] at t
  exact ⟨_,t⟩

theorem Path.extend (p : s.Path a x i j) (q : s.Path b x j l) :
    s.Path (a+b) x i l := by
  obtain ⟨u,h⟩ := p
  obtain ⟨v,g⟩ := q
  have t := g.comp h
  rw [add_comm,Obs.shift_mul,plus_flip (plus j l),plus_chain] at t
  exact ⟨_,t⟩

theorem Path.diag (p : s.Path a x i l) (il : i ≠ l)
    (u : c.Edge x y i j f) (v : c.Edge x y' l j h) :
    s.Direction (a+8*ε) y i j := by
  obtain ⟨t,k⟩ := p
  apply (s.pair u).infer_diag (s.pair v) u.ne v.ne il k (h ^^ f)
  rw [edge,edge,← mul_twist,← twist_mul,twist_xor,Obs.shift_mul,
    plus_flip (plus l j),plus_chain]
  cases h <;> cases f <;> rfl

#print axioms Path.diag
end Attempt

end
end MIPStar.Connes.Square
