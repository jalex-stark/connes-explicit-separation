import Connes.Phase3Small.FlintClosed
import Deprecated.Connes.Phase3Small.Flint
import Deprecated.Connes.CarryGames

/-! Declarations formerly in `Connes.Phase3Small.FlintClosed` that no main theorem uses. -/

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Flint

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 51 53 530 := at_threshold (r:=192) Carry.no

#print axioms closed
end MIPStar.Connes.Phase3Small.Flint
