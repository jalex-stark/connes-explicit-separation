import Connes.Phase3Obstruction.CrossPrice
import Connes.Phase3Obstruction.Plain
import Connes.Phase3Obstruction.Precise

/-!
Combine the three angle estimates as in SkewSum. The symmetric
coefficient 49/64 suffices on the first pair and permits a single
orientation of every section. Keep each local error separate.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central
open AltPort Crown Crown.Grid Weighted Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

def corners {E : Type*} [Add E] (w : Fin 5 → Fin 5 → E) :=
  w 2 3 + (w 2 4 + w 3 4)

def axes {E : Type*} [Add E] (p : Fin 5 → E) :=
  p 0 + p 1 + (p 2 + (p 3 + p 4))

end
end MIPStar.Connes.Phase3Obstruction.Central
