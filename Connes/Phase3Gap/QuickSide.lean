import Connes.Phase3Gap.QuickPair

/-! The half-amplitudes on the side comparisons survive all the
restrictions to two corners. -/
namespace MIPStar.Connes.Phase3Gap.Quick
open Square Square.Attempt Matrix AltPort Win Finset
noncomputable section
variable {n m d k : ℕ} {ε : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y : Fin m} {i j : I} {f : Bool} (s : Attempt c T ε)

theorem side_charge (y : Fin m) {p : K} (h : OnSide i j (c.color y) p) :
    Square.Close (ε/2) ((s.frame.p 0).pick (together i j)*T) (T*(s.Q y).pick (sideBit c y p)) := by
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

theorem near (h : c.Edge x y i j f) :
    Near s.frame i j (s.edge x i j f) (s.B y) := by
  have r := h.tested
  have n := h.ne
  rw [edge,h.sum,Trial.row_edge]
  obtain ⟨a,p,hp,hf⟩ := h
  apply Quick.compare s.frame n (s.Q y) _ (side_charge s y hp)
  apply Square.Close.mono _ (show 2*(ε/2) ≤ ε by linarith)
  apply (s.test x y r).spin _ (fun b => sign b 1) _ (fun _ _ t => congrArg (· ^^ f) t)
  intro l b w v
  have t := of_decide_eq_true v
  simpa [Board.check,a,t,hf] using w

theorem magic (r : J) {p : K} (h : OnSide i j r p) :
    Near s.frame i j (s.frame.F (plus i j)) (s.B (c.Y r)) := by
  rw [joins i j r p h]
  change Near s.frame i j ((s.frame.p 1).shift (move r)) _
  rw [Obs.shift_move]
  have k : OnSide i j (c.color (c.Y r)) p := by rw [c.colorY]; exact h
  apply Quick.compare s.frame (different _ _ _ _ h) _ _ (side_charge s (c.Y r) k)
  apply Square.Close.mono _ (show 2*(ε/2) ≤ ε by linarith)
  apply (s.frame.test 1 r).spin _ (fun b => sign b 1) _ (fun _ _ t => t)
  intro a b v _
  simpa [colsign] using beq_iff_eq.mp v

#print axioms near
#print axioms magic
end
end MIPStar.Connes.Phase3Gap.Quick
