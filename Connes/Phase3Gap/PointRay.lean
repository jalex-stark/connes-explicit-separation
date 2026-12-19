import Connes.Phase3Gap.Point
import Connes.Phase3Obstruction.RayResult

namespace MIPStar.Connes.Phase3Gap.Point
open Crown
theorem no126 : ¬ Point.Witness (tiny 126) := by
  rintro ⟨d,h,B,D,u,t,q⟩
  letI := h
  exact Phase3Obstruction.raw126 u t q

#print axioms no126
end MIPStar.Connes.Phase3Gap.Point
