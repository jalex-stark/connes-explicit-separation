import Connes.Phase3Small.ReedClosed
import Deprecated.Connes.Phase3Small.Reed
import Deprecated.Connes.CarryGames

/-! Declarations formerly in `Connes.Phase3Small.ReedClosed` that no main theorem uses. -/

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Reed

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 54 53 530 := at_threshold (r:=192) Carry.no

#print axioms closed
end MIPStar.Connes.Phase3Small.Reed
