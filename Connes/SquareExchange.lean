module

public import Connes.SquareTrial

@[expose] public section
/-! LINEAR §2. Uniform exchange at a Bob side, valid for every gate
testing the side and in either physical orientation. -/
namespace MIPStar.Connes.Square

open Win
noncomputable section
variable {n m d k : ℕ} {ε a b : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y : Fin m} {i j l : I} {f : Bool}

theorem plus_chain : ∀ i j l, plus (plus i j) (plus j l) = plus i l := by decide

namespace Trial
variable (s : Trial c T ε)

/-- One side with one Bob correction, uniformly over gate occurrences. -/
def Exchange (a : ℝ) (y : Fin m) (i j : I) : Prop :=
  ∀ (x : Fin n) (f : Bool), c.Edge x y i j f →
    Step a (s.frame.atC i) (s.frame.atC j) (s.edge x i j f) (s.B y)

theorem edge_flip (x : Fin n) (i j : I) (f : Bool) :
    (s.edge x i j f)⁻¹ = s.edge x j i f := by
  rw [edge,edge,twist_inv,Obs.shift_inv,plus_flip]

theorem B_inv (y : Fin m) : (s.B y)⁻¹ = s.B y := Obs.row_inv _ _

theorem Exchange.mono {s : Trial c T ε} (h : s.Exchange a y i j) (p : a ≤ b) :
    s.Exchange b y i j := fun x f r => (h x f r).mono p

theorem Exchange.flip {s : Trial c T ε} (h : s.Exchange a y i j) :
    s.Exchange a y j i := by
  intro x f r
  have t := (h x f r.flip).inv
  rwa [edge_flip,B_inv] at t

theorem magic_pair (r : J) {p : K} (h : OnSide i j r p) :
    s.frame.Pair i j (s.frame.F (plus i j)) (s.B (c.Y r)) := by
  rw [joins i j r p h]
  change s.frame.Pair i j ((s.frame.p 1).shift (move r)) _
  rw [Obs.shift_move]
  have k : OnSide i j (c.color (c.Y r)) p := by rw [c.colorY]; exact h
  apply s.frame.compare_pair (different _ _ _ _ h) _ _ (s.side_test (c.Y r) k)
  intro a b _ w
  apply s.frame.test 1 r a b
  have u : colsign b r 1 = sign b 1 := by simp [colsign]
  rwa [u]

/-- All six physical identity edges come from the three columns of the frame. -/
theorem start (r : J) (i j : I) : s.Exchange (40*ε) (c.Y r) i j := by
  intro x f h
  have m := s.pair h
  have t := h.ne
  obtain ⟨_,p,k,_⟩ := h
  rw [c.colorY] at k
  have u := s.frame.shift_step (plus i j) i
  rw [plus_flip (plus i j) i, plus_left, joins i j r p k,
    Magic.B_move,Magic.v,Obs.col_middle] at u
  have a := s.magic_pair r k
  rw [joins i j r p k] at a
  exact (m.copy a t u).mono (by linarith)

/-- Combining two directed bounds gives exchange on any occurrence. -/
theorem combine (h : s.frame.diag i j (s.B y) ≤ a) (g : s.frame.diag j i (s.B y) ≤ a) :
    s.Exchange (4*ε+(a+a)) y i j :=
  fun _ _ r => (s.pair r).exchange r.ne h g

#print axioms start
#print axioms combine

end Trial
end
end MIPStar.Connes.Square
