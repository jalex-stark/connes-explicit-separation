import Connes.Phase3Small.HalfClosed
import Deprecated.Connes.Phase3Small.Half
import Deprecated.Connes.CarryGames

/-! Declarations formerly in `Connes.Phase3Small.HalfClosed` that no main theorem uses. -/

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Half

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 57 55 612 := at_threshold (r:=192) Carry.no

#print axioms closed
end MIPStar.Connes.Phase3Small.Half
