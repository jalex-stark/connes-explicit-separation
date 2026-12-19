import Connes.Phase3Small.SailRotate
import Connes.Phase3Small.MoorProjection
import Connes.Phase3Small.CrewGame

/-! Conjugating a suppressed-side check through the first control
interchanges the two Bob signs on that side. -/
namespace MIPStar.Connes.Phase3Small.Moor
open Square Weft Matrix
open OarA
open Birch (doubled flip flip0 flip1)
open Win (sign side)
noncomputable section
variable {d k : ℕ} {T Z : Rect d k} {ε h : ℝ}
    {s : Attempt (Crew.page Oar.first) T ε} {x : Fin 51} {y : Fin 31} {i j b : I}

abbrev control (s : Attempt (Crew.page Oar.first) T ε) := Crew.control s 0

theorem anti_path (s : Attempt (Crew.page Oar.first) T ε) :
    Crew.Anti (control s) (path s) (hi s) (368*ε) := by
  have a := Crew.anti_step (c:=0) (s:=s) (out s) (by decide)
  have b := Crew.anti_step (c:=0) (s:=s) (back s) (by decide)
  unfold Crew.Anti at a b
  have r := a.add b
  rw [Crew.Anti,hi,Matrix.mul_add, Matrix.mul_add, Matrix.mul_add _ (s.frame.atC 1),
      Matrix.mul_add, neg_add]
  exact r.mono (by linarith)

theorem rotate25 (s : Attempt (Crew.page Oar.first) T ε) (safe : Crew.Safe s)
    (k : OnSide 1 3 ((Crew.page Oar.first).color 25) (side ((Crew.page Oar.first).col 25) b)) :
    Square.Close (687*ε) ((control s).val*(T*(s.Q 25).P b))
      ((T*(s.Q 25).P (flip b))*(s.frame.v 0 0).val) := by
  have e : Square.Close (500*ε) ((path s).val*hi s) (hi s*(s.B 25).val) := by
    have m := Square.Close.add (out s) (back s)
    rw [L,L,R,R,← Matrix.mul_add,← Matrix.add_mul,add_comm (s.frame.atC 3)] at m
    exact (m.trans (recover s safe).symm).mono (by linarith)
  have mm := s.frame.mate 0 0
  have t := Square.Close.lproj mm ((s.frame.p 0).pick_proj (together 1 3))
  rw [L,R,Sharp.u,← Matrix.mul_assoc,Obs.row,← Obs.pick_comm,Matrix.mul_assoc,
    ← Matrix.mul_assoc _ T, Obs.split_pair _ (by decide), Matrix.add_mul] at t
  have z := s.side_test 25 k
  have same : Attempt.sideBit (Crew.page Oar.first) 25 (side ((Crew.page Oar.first).col 25) b) =
      fun c => sign c 0 == sign b 0 := by clear z k; funext c; revert b c; decide
  rw [Obs.split_pair _ (by decide), Matrix.add_mul,same] at z
  have u := Sail.swap_pair (b:=b) (Q:=s.Q 25) (V:=s.frame.v 0 0) (T:=T)
    (ε:=ε) (anti_path s) t e z
  exact u.mono (by linarith)

#print axioms rotate25
#print axioms anti_path
end
end MIPStar.Connes.Phase3Small.Moor
