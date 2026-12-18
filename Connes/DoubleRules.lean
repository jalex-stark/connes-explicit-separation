module

public import Connes.DuoRules

@[expose] public section
/-! DOUBLE §1. Two nested magic squares, each with four outcomes.
The local transcript selects one of sixteen payload slots per question. -/
namespace MIPStar.Connes.Double
open Square
open Win (sign colsign)
open Duo (Site edge)

abbrev Slot := Site × I
abbrev Letter := I × I
abbrev Reply := I × Letter
abbrev Readout (l : ℕ) := J → Fin l → Reply
abbrev Test := Slot → Slot → I → I → Bool

structure Roles where
  row : Site → J
  col : Site → J

variable (w : Roles) (c : Test) {l t : ℕ}

def reach (u v : Slot) : Prop :=
  edge u.1 v.1 ∧ edge (w.row u.1,u.2) (w.col v.1,v.2)

instance (u v : Slot) : Decidable (reach w u v) := by unfold reach; infer_instance

def test (u v : Site) (i j : Letter) : Bool :=
  decide (sign i.1 (w.col v) = colsign j.1 (w.col v) (w.row u)) &&
    c (u,i.1) (v,j.1) i.2 j.2

def check (x y : J) (a b : Reply) : Bool :=
  decide (sign a.1 y = colsign b.1 y x) && test w c (x,a.1) (y,b.1) a.2 b.2

noncomputable def played (f : Readout l) (g : Readout t) :
    Game J J (Fin l) (Fin t) where
  w _ _ := 1
  w_nonneg _ _ := zero_le_one
  V x y a b := check w c x y (f x a) (g y b)

theorem total (f : Readout l) (g : Readout t) : (played w c f g).total = 9 := by
  simp [Game.total,played,J]
  norm_num

end MIPStar.Connes.Double
