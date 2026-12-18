module

public import Connes.Weft.Interface
public import Connes.MuxMeasure
public import Connes.SquarePhase
public import Connes.SquareSide
public import Connes.MuxFourier
public import Connes.MuxRules

@[expose] public section
/-! DUO §5. A site consists of a question and its outer outcome.
Each live site names two inner measurements. Only the first count
addresses use the final letter of the answer. -/
namespace MIPStar.Connes.Duo
open Square
open Win (sign colsign)
abbrev Site := J × I

def edge (u v : Site) := sign u.2 v.1 = colsign v.2 v.1 u.1

instance (u v : Site) : Decidable (edge u v) := by unfold edge; infer_instance

def both (r : J) : K → J := fun _ => r
def read (r : K → J) (i : K) : J ⊕ J := .inr (r i)
def col (j : J) : K → J ⊕ J := fun _ => .inl j

structure Book (α : Type) (n : ℕ) where
  on : Site → Bool
  role : Site → K → α
  count : Site → ℕ
  get : Site → Fin 16 → Fin n
  thin : Site → Bool := fun _ => false

structure Grid (n m : ℕ) where
  a : Book J n
  b : Book (J ⊕ J) m

variable {n m l r : ℕ} (g : Grid n m) (c : Weft.Play n m)

variable {g}

def Here {α : Type} (b : Book α n) (u : Site) (x : K → α) :=
  b.on u = true ∧ b.role u = x

instance {α : Type} [DecidableEq α] (b : Book α n) (u : Site) (x : K → α) :
    Decidable (Here b u x) := by unfold Here; infer_instance

def Live {α : Type} (b : Book α n) (u : Site) (x : K → α) :=
  Here b u x ∧ b.thin u = false

instance {α : Type} [DecidableEq α] (b : Book α n) (u : Site) (x : K → α) :
    Decidable (Live b u x) := by unfold Live; infer_instance

end MIPStar.Connes.Duo
