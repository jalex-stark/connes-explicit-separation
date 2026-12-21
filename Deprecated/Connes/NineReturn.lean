import Connes.NineReturn
import Deprecated.Connes.NineAlice
import Deprecated.Connes.SquarePair

/-! Declarations formerly in `Connes.NineReturn` that no main theorem uses. -/

/-! NINE §2. Sandwiching twice a Bob outcome between the separating
selectors acts as identity on the origin, up to 38 mirror costs. -/
namespace MIPStar.Connes.Nine
open Square Matrix AltPort
open Win (sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ}

variable (g : Magic T ε)
abbrev cut (j : J) := g.W 0 (move j)

end
end MIPStar.Connes.Nine
