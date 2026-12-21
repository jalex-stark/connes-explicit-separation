import Connes.Phase3Small.Snap
import Deprecated.Connes.Phase3Small.Coding

/-! Declarations formerly in `Connes.Phase3Small.Snap` that no main theorem uses. -/

/-! A magic frame with the error charged to each whole bit projection.
This measures the information that is passed down the center paths. -/
namespace MIPStar.Connes.Phase3Small
open Square AltPort Matrix
open Win (sign colsign)
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

namespace Snap
variable (g : Snap T ε)

theorem rev {i j m : J} (h : Third i j m) : Third m j i :=
  ⟨h.2.1.symm,h.1.symm,h.2.2.symm⟩

end Snap
end
end MIPStar.Connes.Phase3Small
