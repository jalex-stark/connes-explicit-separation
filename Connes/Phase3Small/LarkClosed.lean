import Connes.Phase3Small.Lark
import Connes.CarryGames

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Lark

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 50 51 527 := at_threshold (r:=192) Carry.no

theorem uniform (x y : Square.J) : small.toGame.w x y = 1 :=
  Relay.Code.weight mask sheet enc LarkPayload.board x y

#print axioms uniform
#print axioms closed
end MIPStar.Connes.Phase3Small.Lark
