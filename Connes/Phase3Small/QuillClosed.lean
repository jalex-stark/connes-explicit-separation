import Connes.Phase3Small.Quill
import Connes.CarryShift
import Connes.Accel.Walk
import Connes.HingeExtract
import Connes.HingeGames
import Connes.ATCutMass.Channel
import Connes.ATCutMassFit.SixBudget
import Connes.SkewSwing
import Connes.DoubleGames

/-! Specialization to the signed weighted exclusion. -/
namespace MIPStar.Connes.Phase3Small.Quill

theorem uniform (x y : Square.J) : small.toGame.w x y = 1 :=
  Relay.Code.weight mask sheet enc QuillPayload.board x y

#print axioms uniform
end MIPStar.Connes.Phase3Small.Quill
