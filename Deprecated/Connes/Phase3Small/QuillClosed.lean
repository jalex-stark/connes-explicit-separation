import Connes.Phase3Small.QuillClosed
import Deprecated.Connes.Phase3Small.Quill
import Deprecated.Connes.CarryGames

/-! Declarations formerly in `Connes.Phase3Small.QuillClosed` that no main theorem uses. -/

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Quill

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 50 50 527 := at_threshold (r:=192) Carry.no

#print axioms closed
end MIPStar.Connes.Phase3Small.Quill
