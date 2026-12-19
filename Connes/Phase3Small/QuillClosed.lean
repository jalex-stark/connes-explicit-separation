import Connes.Phase3Small.Quill
import Connes.CarryGames

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Quill

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 50 50 527 := at_threshold (r:=192) Carry.no

theorem uniform (x y : Square.J) : small.toGame.w x y = 1 :=
  Relay.Code.weight mask sheet enc QuillPayload.board x y

#print axioms uniform
#print axioms closed
end MIPStar.Connes.Phase3Small.Quill
