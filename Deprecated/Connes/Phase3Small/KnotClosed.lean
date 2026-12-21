import Connes.Phase3Small.KnotClosed
import Deprecated.Connes.Phase3Small.Knot
import Deprecated.Connes.CarryGames

/-! Declarations formerly in `Connes.Phase3Small.KnotClosed` that no main theorem uses. -/

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Knot

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 56 56 530 := at_threshold (r:=192) Carry.no

#print axioms closed
end MIPStar.Connes.Phase3Small.Knot
