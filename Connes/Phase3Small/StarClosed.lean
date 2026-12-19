import Connes.Phase3Small.Star
import Connes.CarryGames

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Star

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 52 52 527 := at_threshold (r:=192) Carry.no

theorem uniform (x y : Square.J) : small.toGame.w x y = 1 :=
  Mask.Code.weight mask sheet enc StarPayload.board x y

#print axioms uniform
#print axioms closed
end MIPStar.Connes.Phase3Small.Star
