import Connes.Phase3Small.PearlClosed
import Deprecated.Connes.Phase3Small.Pearl
import Deprecated.Connes.CarryGames

/-! Declarations formerly in `Connes.Phase3Small.PearlClosed` that no main theorem uses. -/

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Pearl

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 50 53 580 := at_threshold (r:=192) Carry.no

#print axioms closed
end MIPStar.Connes.Phase3Small.Pearl
