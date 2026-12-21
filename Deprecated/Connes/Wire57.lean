import Connes.Wire57
import Deprecated.Connes.WireSound
import Deprecated.Connes.WirePerfect
import Deprecated.Connes.Cove57Perfect
import Deprecated.Connes.Cove57Size
import Deprecated.Connes.Cove57Links

/-! Declarations formerly in `Connes.Wire57` that no main theorem uses. -/

/-! WIRE §5. Explicit shared matching sign questions, from cove57.json.
The finite table and both strategies are checked in the trusted model. -/
namespace MIPStar.Connes.Wire57

open Square Cove57

def game : CGame := Wire.game table plan

theorem weight_bound : (Wire.spec table plan).pairs.length ≤ 838 :=
  (Wire.mass table plan).trans (by rw [Cove57.mass])

theorem sizes : game.nX = 198 ∧ game.nY = 86 ∧ game.nA = 3 ∧ game.nB = 2 ∧
    game.weights.length ≤ 838 :=
  ⟨rfl,rfl,rfl,rfl,(Wire.spec table plan).mass.le.trans weight_bound⟩

theorem commuting : game.coValue = 1 := by
  obtain ⟨G,_,⟨t⟩⟩ := Crest.solution
  exact Wire.perfect valid t.base.nontrivial t.base.involution t.base.central
    (magic t) (fits t)

theorem threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    game.qValue ≤ 1 - Crown.tiny (Wire.bits r 11 10) :=
  Wire.sound usable canRead (by norm_num) (weight_bound.trans (by decide)) h

end MIPStar.Connes.Wire57
