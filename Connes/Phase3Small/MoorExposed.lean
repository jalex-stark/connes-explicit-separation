import Connes.Phase3Small.SailExposed
import Connes.Phase3Small.MoorCorners

/-! Under the D8 sign one can compare a whole masked shift, even
though there is no report on the other branch of that sign. -/
namespace MIPStar.Connes.Phase3Small.Moor
open Square Matrix Weft Finset AltPort
open OarA
open Win (sign)
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

variable (s : Attempt (Crew.page Oar.first) T ε)

theorem branch (safe : Crew.Safe s) (y : Fin 31) (z : I) (h : y ∈ table.choices 33)
    {i j : I} (n : i ≠ j) (u : OnSide i j ((Crew.page Oar.first).color y) (Win.side ((Crew.page Oar.first).col y) z))
    (bad : ∀ a b, Win.side ((Crew.page Oar.first).col y) b = Win.side ((Crew.page Oar.first).col y) z → sign a 2 ≠ sign b 1 →
        table.check 33 y a b = false) :
    Square.Close (10*ε) (P s*((F s).val*(s.frame.atC i+s.frame.atC j)))
      (P s*((s.frame.atC i+s.frame.atC j)*(s.B y).val)) := by
  have j' := s.side_test y u
  rw [Obs.split_pair _ n,Matrix.add_mul] at j'
  have l := (j'.left (F s)).lproj (part_proj (s.P 33) 0 true)
  have r := (j'.right (s.B y)).lproj (part_proj (s.P 33) 0 true)
  have m := Sail.tested (T:=T) (s.P 33) (s.Q y)
    (Attempt.sideBit (Crew.page Oar.first) y (Win.side ((Crew.page Oar.first).col y) z)) s.pos (by
      intro a b e t q
      exact safe _ _ h _ _ (bad a b (of_decide_eq_true t) q) (.inr e))
  exact ((l.trans m).trans r.symm).mono (by linarith)

theorem exposed (safe : Crew.Safe s) :
    Square.Close (10*ε) (P s*((F s).val*hi s)) (P s*(hi s*(s.B 25).val)) :=
  branch s safe 25 2 (by decide) (i:=1) (j:=3) (by decide) (by decide) (by decide)

theorem lower (safe : Crew.Safe s) :
    Square.Close (10*ε) (P s*((F s).val*lo s)) (P s*(lo s*(s.B 26).val)) :=
  branch s safe 26 0 (by decide) (i:=0) (j:=2) (by decide) (by decide) (by decide)

#print axioms Sail.tested
#print axioms exposed
#print axioms lower
end
end MIPStar.Connes.Phase3Small.Moor
