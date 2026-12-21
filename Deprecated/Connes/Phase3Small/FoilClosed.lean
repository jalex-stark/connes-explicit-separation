import Connes.Phase3Small.FoilClosed
import Deprecated.Connes.Phase3Small.Foil
import Deprecated.Connes.CarryGames

/-! Declarations formerly in `Connes.Phase3Small.FoilClosed` that no main theorem uses. -/

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Foil

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 57 53 612 := at_threshold (r:=192) Carry.no

#print axioms closed
end MIPStar.Connes.Phase3Small.Foil
