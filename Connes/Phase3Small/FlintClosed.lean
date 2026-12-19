import Connes.Phase3Small.Flint
import Connes.CarryGames

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Flint

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 51 53 530 := at_threshold (r:=192) Carry.no

theorem uniform (x y : Square.J) : small.toGame.w x y = 1 :=
  Code.weight frame sheet enc FlintPayload.board x y

#print axioms uniform
#print axioms closed
end MIPStar.Connes.Phase3Small.Flint
