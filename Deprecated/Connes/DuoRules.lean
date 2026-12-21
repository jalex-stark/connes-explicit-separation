import Connes.DuoRules
import Deprecated.Connes.MuxMeasure
import Deprecated.Connes.MuxFourier
import Deprecated.Connes.CrownWitness
import Deprecated.Connes.SquareBoard

/-! Declarations formerly in `Connes.DuoRules` that no main theorem uses. -/

/-! DUO §5. A site consists of a question and its outer outcome.
Each live site names two inner measurements. Only the first count
addresses use the final letter of the answer. -/
namespace MIPStar.Connes.Duo
open Square
open Win (sign colsign)

def both (r : J) : K → J := fun _ => r
def read (r : K → J) (i : K) : J ⊕ J := .inr (r i)
def col (j : J) : K → J ⊕ J := fun _ => .inl j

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
