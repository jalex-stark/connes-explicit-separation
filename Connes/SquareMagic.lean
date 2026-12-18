module

public import Connes.SquareEvent

@[expose] public section
/-! SQUARES §3.1. The signed row and column identities and the
approximate column laws for Alice on the original state. -/
namespace MIPStar.Connes.Square

open ThomGame.Analysis Win
noncomputable section
variable {d k : ℕ} {ε : ℝ}

abbrev J := Fin 3

/-- Each row reports two signs and their product. -/
def Obs.row (p : Obs d) (j : J) : U d := p.spin (fun a => sign a j)

/-- The column with index 2 reports a negative product. -/
def Obs.col (p : Obs d) (j i : J) : U d := p.spin (fun b => colsign b j i)

theorem Obs.row_mul (p : Obs d) : p.row 0 * p.row 1 = p.row 2 := by
  rw [row,row,row,spin_mul]
  rfl

theorem Obs.row_inv (p : Obs d) (j : J) : (p.row j)⁻¹ = p.row j := p.spin_inv _

theorem Obs.row_comm (p : Obs d) (i j : J) : p.row i * p.row j = p.row j * p.row i :=
  p.spin_comm _ _

theorem Obs.row_sq (p : Obs d) (j : J) : p.row j * p.row j = 1 := p.spin_sq _

theorem Obs.col_comm (p : Obs d) (j : J) :
    p.col j 0 * p.col j 1 = p.col j 1 * p.col j 0 := p.spin_comm _ _

theorem Obs.col_first (p : Obs d) (j : J) : p.col j 0 = p.row 0 := by
  rw [col,row]
  congr 1; funext i
  simp [colsign]

theorem Obs.col_middle (p : Obs d) (j : J) : p.col j 1 = p.row 1 := by
  rw [col,row]
  congr 1; funext i
  simp [colsign]

theorem Obs.col_mul (p : Obs d) (j : J) :
    p.col j 0 * p.col j 1 = if j = 2 then -p.col j 2 else p.col j 2 := by
  rw [col_first,col_middle,row_mul,col,row]
  split
  · rw [← spin_not]
    congr 1; funext i
    simp_all [colsign]
  · congr 1; funext i
    simp_all [colsign]

/-- Exactly the nine comparisons and no projectivity assumptions outside
individual measurements. -/
structure Magic (T : Rect d k) (ε : ℝ) where
  p : J → Obs d
  q : J → Obs k
  pos : 0 ≤ ε
  test : ∀ i j a b, sign a j ≠ colsign b j i →
    32*Square.size ((p i).P a*T*(q j).P b) ≤ ε

namespace Magic

variable {T : Rect d k} (g : Magic T ε)

/-- The actual cells on the two sides. -/
abbrev u (i j : J) := (g.p i).row j
abbrev v (i j : J) := (g.q j).col j i

theorem mate (i j : J) : Step ε T T (g.u i j) (g.v i j) :=
  agree g.pos _ _ (g.test i j)

theorem good (j : J) (hj : j ≠ 2) : AtVec T (3*ε) (g.u 0 j*g.u 1 j) (g.u 2 j) := by
  have m := (g.mate 0 j).comp (g.mate 1 j)
  unfold v at m
  rw [Obs.col_mul, ite_eq_right hj] at m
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
  rw [Obs.col_mul,ite_eq_left rfl] at m
  have h := Close.neg m
  rw [R_neg,neg_neg,← L_neg] at h
  have w : Step (ε+ε) T T (-(g.u 0 2*g.u 1 2)) (g.v 2 2) := h
  rw [show g.u 2 0*g.u 2 1 = g.u 2 2 from (g.p 2).row_mul]
  exact ((g.mate 2 2).same w).mono (by linarith)

#print axioms good
#print axioms commute
#print axioms bad

end Magic
end
end MIPStar.Connes.Square
