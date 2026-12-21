import Connes.WireWin
import Deprecated.Connes.TritViews
import Deprecated.Connes.WireLabels

/-! Declarations formerly in `Connes.WireWin` that no main theorem uses. -/

/-! WIRE §2. A sign query is answered with the corresponding two-sided
box. The label on each side is the exact ratio of the potential values.
This also permits partial occurrences, for which the unused label comes
from the same gate. -/
namespace MIPStar.Connes.Wire

open Square Trit
open Win hiding K size
noncomputable section

variable {n m w : ℕ} (c : Board n m) (s : Plan n w) {G : Type} [Group G]
  (z : Fin m → K → G) (v : Fin n → I → G)

variable {c s z v} {l : G}

theorem send_phase {j : J} (b : I) :
    send c (c.X 0,j) b = phase j (side (some j) b) := by
  simp only [send,mode,c.rowX,Option.getD_some,physical]

end
end MIPStar.Connes.Wire
