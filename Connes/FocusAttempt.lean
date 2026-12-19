import Connes.FocusPair

/-! FOCUS §3. Obtain the correct comparisons from whole-answer
tests. No individual event or maximum over outcomes appears. -/
namespace MIPStar.Connes.Square
open Matrix AltPort Win
noncomputable section
variable {n m d k : ℕ} {ε : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y : Fin m} {i j : I} {f : Bool}

structure Attempt (c : Board n m) (T : Rect d k) (ε : ℝ) where
  P : Fin n → Obs d
  Q : Fin m → Obs k
  pos : 0 ≤ ε
  test : ∀ x y, y ∈ c.choices x → Test T (P x) (Q y) (c.check x y) (c.color y) (ε/2)

namespace Attempt
variable (s : Attempt c T ε)

def frame : Sharp T ε where
  p i := s.P (c.X i)
  q j := s.Q (c.Y j)
  pos := s.pos
  test i j := by
    have t := s.test _ _ (c.tested_magic i j)
    simpa only [Test,Board.check,c.rowX,c.colY,c.colorY] using t

abbrev B (y : Fin m) := (s.Q y).row 1

theorem depends : ∀ i j z p, OnSide i j z p → Depends z (together i j) := by
  unfold Depends
  decide

def sideBit (c : Board n m) (y : Fin m) (p : K) : Bits :=
  fun b => decide (side (c.col y) b = p)

theorem side_test (y : Fin m) {p : K} (h : OnSide i j (c.color y) p) :
    Close ε ((s.frame.p 0).pick (together i j)*T) (T*(s.Q y).pick (sideBit c y p)) := by
  apply Close.mono _ (show ε/2 ≤ ε by linarith only [s.pos])
  apply (s.test _ _ (c.first y)).all _ _ (depends _ _ _ _ h)
  intro a b w
  by_contra bad
  unfold sideBit at bad
  simp only [Board.check,c.rowX] at w
  cases u : c.col y with
  | none =>
    rw [u] at bad w
    obtain ⟨a1,a2⟩ := misses i j _ _ _ a h bad
    simp [a1,a2] at w
  | some j =>
    rw [u] at bad w
    have eq : c.color y = j := c.matchCol y j u
    rw [← eq] at bad w
    exact aligned i _ _ _ a b h bad (beq_iff_eq.mp w)

def edge (x : Fin n) (i j : I) (f : Bool) := twist f ((s.P x).shift (plus i j))

theorem pair (h : c.Edge x y i j f) :
    s.frame.Pair i j (s.edge x i j f) (s.B y) := by
  have r := h.tested
  have n := h.ne
  rw [edge,h.sum,Trial.row_edge]
  obtain ⟨a,p,hp,hf⟩ := h
  apply s.frame.compare_pair n (s.Q y) _ (s.side_test y hp)
  apply Close.mono _ (show 2*(ε/2) ≤ ε by linarith)
  apply (s.test x y r).spin _ (fun b => sign b 1) _ (fun _ _ t => congrArg (· ^^ f) t)
  intro l b w v
  have t := of_decide_eq_true v
  simpa [Board.check,a,t,hf] using w

theorem magic_pair (r : J) {p : K} (h : OnSide i j r p) :
    s.frame.Pair i j (s.frame.F (plus i j)) (s.B (c.Y r)) := by
  rw [joins i j r p h]
  change s.frame.Pair i j ((s.frame.p 1).shift (move r)) _
  rw [Obs.shift_move]
  have k : OnSide i j (c.color (c.Y r)) p := by rw [c.colorY]; exact h
  apply s.frame.compare_pair (different _ _ _ _ h) _ _ (s.side_test (c.Y r) k)
  apply Close.mono _ (show 2*(ε/2) ≤ ε by linarith)
  apply (s.frame.test 1 r).spin _ (fun b => sign b 1) _ (fun _ _ t => t)
  intro a b v _
  simpa [colsign] using beq_iff_eq.mp v

#print axioms pair
#print axioms magic_pair
end Attempt
end
end MIPStar.Connes.Square
