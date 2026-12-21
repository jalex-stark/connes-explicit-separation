import Connes.Phase3Small.LarkClosed
import Deprecated.Connes.Phase3Small.Lark
import Deprecated.Connes.CarryGames

/-! Declarations formerly in `Connes.Phase3Small.LarkClosed` that no main theorem uses. -/

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Lark

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 50 51 527 := at_threshold (r:=192) Carry.no

#print axioms closed
end MIPStar.Connes.Phase3Small.Lark
