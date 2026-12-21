import Deprecated.Connes.Phase3Small.BirchMeasureBase
import Deprecated.Connes.Phase3Small.BirchAnti
import Deprecated.Connes.Phase3Small.DockRead

/-! Declarations formerly in `Connes.Phase3Small.BirchMeasure` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Birch
open Square Weft Matrix Finset
open Win (sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε h : ℝ}

theorem flip2 (a : I) : sign (flip a) 2 = !(sign a 2) := by revert a; decide

end
end MIPStar.Connes.Phase3Small.Birch
