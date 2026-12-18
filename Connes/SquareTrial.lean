module

public import Connes.SquareBoard

@[expose] public section
/-! LINEAR §2. Convert every supported pair of the explicit table to
the appropriate measurement comparisons. -/
namespace MIPStar.Connes.Square

open Matrix ThomGame.Analysis Win
noncomputable section
variable {n m d k : ℕ} {ε : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y : Fin m} {i j : I} {f : Bool}

/-- An arbitrary projective strategy with bounded losing amplitudes on
tested questions. No dimension, rank or phase conventions are hidden. -/
structure Trial (c : Board n m) (T : Rect d k) (ε : ℝ) where
  P : Fin n → Obs d
  Q : Fin m → Obs k
  pos : 0 ≤ ε
  test : ∀ x y, y ∈ c.choices x → ∀ a b, c.check x y a b = false →
    32*Square.size ((P x).P a*T*(Q y).P b) ≤ ε

namespace Trial
variable (s : Trial c T ε)

def frame : Magic T ε where
  p i := s.P (c.X i)
  q j := s.Q (c.Y j)
  pos := s.pos
  test i j a b h := s.test _ _ (c.tested_magic i j) a b (by
    simpa only [Board.check,c.rowX,c.colY,beq_eq_false_iff_ne] using h)

abbrev B (y : Fin m) := (s.Q y).row 1

theorem side_test (y : Fin m) {p : K} (h : OnSide i j (c.color y) p) (a b : I)
    (bad : together i j a ≠ decide (side (c.col y) b = p)) :
    32*Square.size ((s.frame.p 0).P a*T*(s.Q y).P b) ≤ ε := by
  apply s.test _ _ (c.first y)
  simp only [Board.check,c.rowX]
  cases u : c.col y with
  | none =>
    rw [u] at bad
    obtain ⟨a1,a2⟩ := misses i j _ _ _ a h bad
    simp [a1,a2]
  | some j =>
    rw [u] at bad
    have eq : c.color y = j := by
      exact c.matchCol y j u
    rw [← eq] at bad ⊢
    exact beq_eq_false_iff_ne.mpr (aligned i _ _ _ a b h bad)

/-- The actual signed edge action in an Alice gate. -/
def edge (x : Fin n) (i j : I) (f : Bool) := twist f ((s.P x).shift (plus i j))

theorem row_edge (p : Obs d) (j : J) (f : Bool) :
    twist f (p.shift (move j)) = p.spin (fun a => sign a j ^^ f) := by
  rw [Obs.shift_move,Obs.row]
  cases f
  · simp [twist]
  · simp only [Bool.xor_true,Obs.spin_not,twist,ite_true]

theorem pair (h : c.Edge x y i j f) :
    s.frame.Pair i j (s.edge x i j f) (s.B y) := by
  have r := h.tested
  have n := h.ne
  rw [edge,h.sum,row_edge]
  obtain ⟨a,p,hp,hf⟩ := h
  apply s.frame.compare_pair n (s.Q y) _ (s.side_test y hp)
  intro l b v w
  apply s.test x y r l b
  have t := of_decide_eq_true v
  simp only [Board.check,a,t,hf]
  simp [w]

#print axioms pair

end Trial
end
end MIPStar.Connes.Square
