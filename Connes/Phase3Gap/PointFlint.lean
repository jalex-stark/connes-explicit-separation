import Connes.Phase3Gap.Point
import Connes.Phase3Obstruction.FlintResult

namespace MIPStar.Connes.Phase3Gap.Point
open Crown
theorem no125 : ¬ Point.Witness (tiny 125) := by
  rintro ⟨d,h,B,D,u,t,q⟩
  letI := h
  exact Phase3Obstruction.raw125 u t q

#print axioms no125
end MIPStar.Connes.Phase3Gap.Point
