import Connes.Phase3Small.Foil
import Connes.CarryGames

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Foil

/-- The closed game statement with question minimality. -/
theorem closed : Duo.Result small 57 53 612 := at_threshold (r:=192) Carry.no

theorem uniform (x y : Square.J) : small.toGame.w x y = 1 :=
  Code.weight frame sheet enc Saber.Balance.board x y

#print axioms uniform
#print axioms closed
end MIPStar.Connes.Phase3Small.Foil
