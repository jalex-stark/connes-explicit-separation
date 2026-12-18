module

public import Connes.SquarePhase

@[expose] public section
/-! SQUARES §3.1. The four shifts form an exact action, independent of
the state. Their signs on the first-row coordinates are approximate. -/
namespace MIPStar.Connes.Square

open Win
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

/-- Addition of the two Gray bits. -/
def plus (i j : I) : I :=
  ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] i j

/-- Each matching is a translation. -/
def move : J → I := ![1,3,2]

def ch (i : I) (j : J) := sign (gray i) j

def wave (i : I) (a : I) : Bool :=
  ![false, sign a 0, sign a 2, sign a 1] i

theorem gray_gray : ∀ i, gray (gray i) = i := by decide
theorem plus_self : ∀ i, plus i i = 0 := by decide
theorem plus_zero : ∀ i, plus i 0 = i := by decide
theorem plus_flip : ∀ i j, plus i j = plus j i := by decide
theorem plus_left : ∀ i j, plus i (plus i j) = j := by decide
theorem plus_ends : ∀ m p, plus (ends m p).1 (ends m p).2 = move m := by decide
theorem wave_plus : ∀ i j a, (wave i a ^^ wave j a) = wave (plus i j) a := by decide
theorem wave_move : ∀ m a, wave (move m) a = sign a m := by decide
theorem ch_plus : ∀ i j m, (ch i m ^^ ch j m) = ch (plus i j) m := by decide
theorem ch_row : ∀ i, ch i 2 = (ch i 0 ^^ ch i 1) := by decide

/-- Exact shifts built from the second row. -/
def Obs.shift (p : Obs d) (i : I) := p.spin (wave i)

theorem Obs.shift_mul (p : Obs d) (i j : I) :
    p.shift i * p.shift j = p.shift (plus i j) := by
  rw [shift,shift,shift,spin_mul]
  exact congrArg p.spin (funext (wave_plus i j))

theorem Obs.shift_zero (p : Obs d) : p.shift 0 = 1 := by
  apply Subtype.ext
  exact p.eval_one

theorem Obs.shift_move (p : Obs d) (m : J) : p.shift (move m) = p.row m :=
  congrArg p.spin (funext (wave_move m))

theorem Obs.shift_inv (p : Obs d) (i : I) : (p.shift i)⁻¹ = p.shift i := p.spin_inv _

namespace Magic
variable (g : Magic T ε)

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

end Magic
end
end MIPStar.Connes.Square
