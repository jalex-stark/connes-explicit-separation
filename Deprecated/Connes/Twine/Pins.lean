import Connes.Twine.Pins
import Deprecated.Connes.Twine.FramePerfect
import Deprecated.Connes.HalfStack.Dimension
import Deprecated.Connes.Direct.Regular

/-! Declarations formerly in `Connes.Twine.Pins` that no main theorem uses. -/

/-! WIRE §5. Explicit shared matching sign questions, from Twine/chosen.json.
The finite table and both strategies are checked in the trusted model. -/
namespace MIPStar.Connes.Twine.Pins

open Square Frame

def game : CGame := Wire.game table plan

theorem commuting : game.coValue = 1 := by
  obtain ⟨G,_,⟨t⟩⟩ := Twine.solution
  exact Wire.perfect valid t.base.nontrivial t.base.involution t.base.central
    (magic t) (fits t)

end MIPStar.Connes.Twine.Pins
