import Connes.Phase3Small.BirchColumn
import Deprecated.Connes.Phase3Small.BirchMeasure

/-! Declarations formerly in `Connes.Phase3Small.BirchColumn` that no main theorem uses. -/

/-! Conjugating a suppressed-side check through the first control
interchanges the two Bob signs on that side. -/
namespace MIPStar.Connes.Phase3Small.Birch
open Square Weft Matrix
open Win (sign side)
noncomputable section
variable {d k : ℕ} {T Z : Rect d k} {ε h : ℝ}
    {s : Attempt page T ε} {x : Fin 51} {y : Fin 31} {i j b : I}

theorem swap_pair {C A : U d} {V : U k} {Q : Obs k}
    (anti : Anti C A Z h)
    (m : Square.Close ε (C.val*Z) (Z*V.val))
    (e : Square.Close (3*ε) (A.val*Z) (Z*(Q.row 1).val))
    (z : Square.Close ε Z (T*part Q 0 (sign b 0))) :
    Square.Close ((h+12*ε)/2) (C.val*(T*Q.P b)) ((T*Q.P (flip b))*V.val) := by
  have first := ((z.symm.left C).trans m).trans (z.right V)
  have v := ((z.symm.right (Q.row 1)).left C).trans (e.symm.left C)
  have w := ((m.left A).trans (by
    rw [← Matrix.mul_assoc]
    exact e.right V)).trans ((z.right (Q.row 1)).right V)
  have a := Square.Close.neg anti
  rw [neg_neg] at a
  have p := (v.trans a.symm).trans w.neg
  have t := first.add (p.pm (sign b 1))
  apply Tilt.halve
  rw [← Matrix.mul_add,← Matrix.add_mul _ _ V.val,doubled,doubled,flip0,flip1,
    Matrix.mul_add, Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  have g : pm (!(sign b 1)) = -pm (sign b 1) := by cases sign b 1 <;> simp [pm]
  rw [g,neg_smul,← smul_neg]
  exact t.mono (by linarith)

theorem rotate {m : ℕ}
    (p : s.Cross m y i j) (e : page.Edge x y i j false)
    (a : ch i 0 ≠ ch j 0) (k : OnSide i j (page.color y) (side (page.col y) b))
    (r : page.col y = none) (u : m ≤ 620) :
    Square.Close (1250*ε) ((control s).val*(T*(s.Q y).P b))
      ((T*(s.Q y).P (flip b))*(s.frame.v 0 0).val) := by
  have anti := paired p e a
  have mm := s.frame.mate 0 0
  have t := Square.Close.lproj mm ((s.frame.p 0).pick_proj (together i j))
  rw [L,R,Sharp.u,← Matrix.mul_assoc,Obs.row,← Obs.pick_comm,Matrix.mul_assoc,
    ← Matrix.mul_assoc _ T, Obs.split_pair _ e.ne, Matrix.add_mul] at t
  have h := s.pair e
  rw [Attempt.edge,e.sum,Obs.shift_move,twist,if_neg (by decide)] at h
  have z := s.side_test y k
  have same : Attempt.sideBit page y (side (page.col y) b) =
      fun c => sign c 0 == sign b 0 := by
    unfold Attempt.sideBit
    rw [r]
    exact (show ∀ b : I, (fun c => decide (side none c = side none b)) =
      fun c => sign c 0 == sign b 0 by intro b; funext c; revert b c; decide) b
  rw [Obs.split_pair _ e.ne, Matrix.add_mul,same] at z
  have out := swap_pair (b:=b) (Q:=s.Q y) (V:=s.frame.v 0 0) (T:=T)
    (ε:=ε) anti t h z
  apply out.mono
  have z' : (m : ℝ)*ε ≤ 620*ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast u) s.pos
  linarith only [z',s.pos]

#print axioms swap_pair
#print axioms rotate
end
end MIPStar.Connes.Phase3Small.Birch
