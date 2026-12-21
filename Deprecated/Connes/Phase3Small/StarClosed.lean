import Deprecated.Connes.Phase3Small.StarClosedBase
import Deprecated.Connes.Phase3Small.Star
import Deprecated.Connes.CarryGames

/-! Declarations formerly in `Connes.Phase3Small.StarClosed` that no main theorem uses. -/

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Star

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 52 52 527 := at_threshold (r:=192) Carry.no

end MIPStar.Connes.Phase3Small.Star
