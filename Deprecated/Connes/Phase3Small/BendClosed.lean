import Connes.Phase3Small.BendClosed
import Deprecated.Connes.Phase3Small.Bend
import Deprecated.Connes.CarryGames

/-! Declarations formerly in `Connes.Phase3Small.BendClosed` that no main theorem uses. -/

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Bend

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 52 55 580 := at_threshold (r:=192) Carry.no

#print axioms closed
end MIPStar.Connes.Phase3Small.Bend
