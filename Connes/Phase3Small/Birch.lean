import Connes.Braid.FrameTable
import Connes.SquareBudget

/-! Temporarily omit the two side gates at each of two rows.
The original board remains the source of the encoded game. -/
namespace MIPStar.Connes.Phase3Small.Birch
open Square Win

def trimmed (x : Fin 51) : Bool := x == 43 || x == 34

def page : Board 51 31 :=
  { Braid.Frame.table with slot := fun x t z =>
      if (trimmed x && (t != 1)) then none else Braid.Frame.table.slot x t z }

def spare (x : Fin 51) (y : Fin 31) : Bool :=
  (x == 43 && (y == 11 || y == 30)) || (x == 34 && (y == 4 || y == 25))

end MIPStar.Connes.Phase3Small.Birch
