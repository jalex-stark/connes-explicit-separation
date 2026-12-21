import Connes.Phase3Small.CordClosed
import Deprecated.Connes.Phase3Small.Cord
import Deprecated.Connes.CarryGames

/-! Declarations formerly in `Connes.Phase3Small.CordClosed` that no main theorem uses. -/

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Cord

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 54 55 530 := at_threshold (r:=192) Carry.no

#print axioms closed
end MIPStar.Connes.Phase3Small.Cord
