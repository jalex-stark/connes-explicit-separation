import Connes.FocusBits

/-! FOCUS §2. The frame at the sharper amplitude.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Square
open Matrix AltPort Win Finset
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

structure Sharp (T : Rect d k) (ε : ℝ) where
  p : J → Obs d
  q : J → Obs k
  pos : 0 ≤ ε
  test : ∀ i j, Test T (p i) (q j) (fun a b => sign a j == colsign b j i) j (ε/2)

namespace Sharp

variable {T : Rect d k} (g : Sharp T ε)

/-- The actual cells on the two sides. -/
abbrev u (i j : J) := (g.p i).row j
abbrev v (i j : J) := (g.q j).col j i

theorem mate (i j : J) : Step ε T T (g.u i j) (g.v i j) := by
  have u := (g.test i j).signs (fun a => sign a j) (fun b => colsign b j i)
    (fun _ _ h => h) (fun _ _ h => beq_iff_eq.mp h)
  exact u.mono (by linarith)

theorem good (j : J) (hj : j ≠ 2) : AtVec T (3*ε) (g.u 0 j*g.u 1 j) (g.u 2 j) := by
  have m := (g.mate 0 j).comp (g.mate 1 j)
  unfold v at m
  rw [Obs.col_mul, if_neg hj] at m
  exact (m.same (g.mate 2 j)).mono (by linarith)

theorem commute (j : J) :
    AtVec T (4*ε) (g.u 1 j * g.u 0 j) (g.u 0 j * g.u 1 j) := by
  have m := (g.mate 1 j).comp (g.mate 0 j)
  unfold v at m
  rw [← Obs.col_comm] at m
  exact (m.same ((g.mate 0 j).comp (g.mate 1 j))).mono (by linarith)

theorem bad : AtVec T (3*ε) (g.u 2 0*g.u 2 1) (-(g.u 0 2*g.u 1 2)) := by
  have m := (g.mate 0 2).comp (g.mate 1 2)
  unfold v at m
  rw [Obs.col_mul,if_pos rfl] at m
  have h := Close.neg m
  rw [R_neg,neg_neg,← L_neg] at h
  have w : Step (ε+ε) T T (-(g.u 0 2*g.u 1 2)) (g.v 2 2) := h
  rw [show g.u 2 0*g.u 2 1 = g.u 2 2 from (g.p 2).row_mul]
  exact ((g.mate 2 2).same w).mono (by linarith)

#print axioms good
#print axioms commute
#print axioms bad

end Sharp

namespace Sharp

variable (g : Sharp T ε)

/-- Both orderings of the first two columns have the same row products. -/
theorem prod (i : J) {j m : J} (h : (j = 0 ∧ m = 1) ∨ (j = 1 ∧ m = 0)) :
    g.u i j * g.u i m = g.u i 2 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (g.p i).row_mul
  · exact ((g.p i).row_comm _ _).trans (g.p i).row_mul

theorem crossed {j m : J} (h : (j = 0 ∧ m = 1) ∨ (j = 1 ∧ m = 0)) :
    AtVec T (13*ε) (g.u 1 j*g.u 0 m) (-(g.u 0 m*g.u 1 j)) := by
  have a := (g.good j (by rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide)).right (g.mate 2 m)
  have b := (g.good m (by rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide)).left
    (g.u 0 j*g.u 1 j)
  have c := b.trans a
  rw [g.prod 2 h,← g.prod 2 (Or.inl ⟨rfl,rfl⟩)] at c
  have e := (c.trans g.bad).left (g.u 0 j)⁻¹
  rw [← g.prod 0 h,← g.prod 1 h,prod_neg, mul_assoc (g.u 0 j),mul_assoc (g.u 0 j),
    inv_mul_cancel_left,inv_mul_cancel_left, ← mul_assoc, ← mul_assoc,← neg_prod] at e
  exact (e.cancel_right (g.mate 1 m)).mono (by linarith)

theorem cb : AtVec T (13*ε) (g.u 1 0*g.u 0 1) (-(g.u 0 1*g.u 1 0)) :=
  g.crossed (Or.inl ⟨rfl,rfl⟩)

theorem da : AtVec T (13*ε) (g.u 1 1*g.u 0 0) (-(g.u 0 0*g.u 1 1)) :=
  g.crossed (Or.inr ⟨rfl,rfl⟩)

#print axioms cb
#print axioms da

end Sharp

namespace Sharp
variable (g : Sharp T ε)

/-- Alice and Bob frame unitaries. -/
abbrev F (i : I) := (g.p 1).shift i

def B (i : I) : U k := ![1,g.v 1 0,g.v 1 2,g.v 1 1] i

theorem B_move (m : J) : g.B (move m) = g.v 1 m := by fin_cases m <;> rfl

theorem F_mul (i j : I) : g.F i * g.F j = g.F (plus i j) := (g.p 1).shift_mul i j
theorem F_zero : g.F 0 = 1 := (g.p 1).shift_zero
theorem F_inv (i : I) : (g.F i)⁻¹ = g.F i := (g.p 1).shift_inv i

theorem F_mate (i : I) : Step ε T T (g.F i) (g.B i) := by
  fin_cases i
  · change Step ε T T (g.F 0) 1
    rw [g.F_zero]; exact (Step.one T).mono g.pos
  · exact g.mate 1 0
  · exact g.mate 1 2
  · exact g.mate 1 1

theorem each (i : I) (m : J) (hm : m = 0 ∨ m = 1) :
    Slide T (19*ε) (g.F i) (g.u 0 m) (ch i m) := by
  have z := g.pos
  have a : Slide T (13*ε) (g.u 1 0) (g.u 0 1) true := g.cb
  have b : Slide T (13*ε) (g.u 1 1) (g.u 0 0) true := g.da
  have c : Slide T (4*ε) (g.u 1 0) (g.u 0 0) false := g.commute 0
  have e : Slide T (4*ε) (g.u 1 1) (g.u 0 1) false := g.commute 1
  have zero : Slide T (19*ε) (g.F 0) (g.u 0 m) (ch 0 m) := by
    rw [Slide,g.F_zero,one_mul,mul_one,show ch 0 m = false by
      rcases hm with rfl | rfl <;> decide]
    exact (AtVec.refl _ _).mono (by linarith)
  have w : g.u 1 0*g.u 1 1 = g.F 2 := (g.p 1).row_mul
  fin_cases i
  · exact zero
  · rcases hm with rfl|rfl
    · exact c.mono (by linarith)
    · exact a.mono (by linarith)
  · change Slide _ _ (g.F 2) _ _
    rw [← w]
    rcases hm with rfl|rfl
    · exact (c.prepend b (g.mate 1 1)).mono (by linarith)
    · exact (a.prepend e (g.mate 1 1)).mono (by linarith)
  · rcases hm with rfl|rfl
    · exact b.mono (by linarith)
    · exact e.mono (by linarith)

theorem slide (i : I) (m : J) :
    Slide T (40*ε) (g.F i) (g.u 0 m) (ch i m) := by
  have z := g.pos
  fin_cases m
  · exact (g.each i 0 (Or.inl rfl)).mono (by linarith)
  · exact (g.each i 1 (Or.inr rfl)).mono (by linarith)
  · have w := (g.each i 0 (Or.inl rfl)).append (g.each i 1 (Or.inr rfl)) (g.mate 0 1)
    rw [g.prod 0 (Or.inl ⟨rfl,rfl⟩), ← ch_row] at w
    exact w.mono (by linarith)

#print axioms F_mate
#print axioms slide

end Sharp

end
end MIPStar.Connes.Square
