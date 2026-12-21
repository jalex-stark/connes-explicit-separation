import Connes.TerminalProfile
import Deprecated.Connes.Relax.Domain
import Deprecated.Connes.CrownFinish
import Deprecated.Connes.Relax.Shift
import Deprecated.Connes.Relax.Locate
import Deprecated.Connes.Move.Main

/-! Declarations formerly in `Connes.TerminalProfile` that no main theorem uses. -/

/-! TERMINAL §1. Variable constants for transport and the final return.
All displacement costs except lost trace are measured in root units. -/
namespace MIPStar.Connes.Terminal

open AltPort
noncomputable section

namespace Profile
variable (p : Profile)

end Profile

variable {h m : ℕ} (p : Profile)

def thermal : Profile :=
  ⟨256,(1/2)^33,(1/2)^52,21*(1/2)^40,3*(1/2)^33,(1/2)^17,(1/2)^16,(1/2)^29⟩

theorem thermal_valid : thermal.Valid := by
  constructor <;> norm_num [thermal,Profile.rounding,Profile.price,Profile.forward,
    Profile.nested,Profile.test,Profile.reverse,Crown.tiny]

end
end MIPStar.Connes.Terminal
