import Connes.WideStripe
import Deprecated.Connes.NineGate
import Deprecated.Connes.NineBob

/-! Declarations formerly in `Connes.WideStripe` that no main theorem uses. -/

/-! DUO §1. All outcomes of a column, on the two corners it selects. -/
namespace MIPStar.Connes.Wide
open Square Matrix AltPort
open Win (sign colsign gray side ends)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ}

theorem low_bit : ∀ j b, ch (lo j b) j = sign b 0 := by decide

variable (g : Magic T ε)

end
end MIPStar.Connes.Wide
