import Connes.CrownModel
import Deprecated.Connes.Spin
import Deprecated.Connes.CrownSpec

/-! Declarations formerly in `Connes.CrownModel` that no main theorem uses. -/

/-! The four signed letters as actual permutations, CROWN.md §1.
Combining the two order constraints also gives the three-letter model.
The sign commutes with every generator and is not the identity. -/
namespace MIPStar.ConnesCrown

open ConnesSeven ConnesLamp Equiv
open scoped Classical
noncomputable section

variable {G H : Type} [Group G] [Group H]

attribute [local instance] MIPStar.ConnesCrown.flagOrder

/-- A three-generator signed solution in the same group. -/
theorem three_model :
    ∃ s t y : Ambient, Three s t y ∧ mark (s^3) (s^19) t y ^ 2 = J :=
  (signed J).mp ⟨_,_,_,_,realization,odd⟩

end
end MIPStar.ConnesCrown
