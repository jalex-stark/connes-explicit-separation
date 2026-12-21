import Connes.SquareBoard
import Deprecated.Connes.SquarePair

/-! Declarations formerly in `Connes.SquareBoard` that no main theorem uses. -/

/-! SQUARES §1. A finite game table with separate question indices for
rows, columns, gates and boxes. All answer bits are computed directly. -/
namespace MIPStar.Connes.Square

open Win

namespace Board

variable {n m : ℕ} (c : Board n m)

instance (x : Fin n) (y : Fin m) (i j : I) (f : Bool) :
    Decidable (c.Edge x y i j f) := by unfold Edge; infer_instance

variable {c} {x : Fin n} {y : Fin m} {i j : I} {f : Bool}

end Board
end MIPStar.Connes.Square
