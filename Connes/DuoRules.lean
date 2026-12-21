import Connes.Weft.Interface
import Connes.MuxMeasure
import Connes.SquarePhase
import Connes.SquareSide
import Connes.MuxRules

/-! DUO §5. A site consists of a question and its outer outcome.
Each live site names two inner measurements. Only the first count
addresses use the final letter of the answer. -/
namespace MIPStar.Connes.Duo
open Square
open Win (sign colsign)
abbrev Site := J × I

def edge (u v : Site) := sign u.2 v.1 = colsign v.2 v.1 u.1

instance (u v : Site) : Decidable (edge u v) := by unfold edge; infer_instance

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

end MIPStar.Connes.Duo
