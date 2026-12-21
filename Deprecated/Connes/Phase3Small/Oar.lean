import Deprecated.Connes.Phase3Small.OarBase
import Deprecated.Connes.FocusLinks

/-! Declarations formerly in `Connes.Phase3Small.Oar` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Oar
open Crew

def third : Gates := fun x =>
  if x=46 ∨ x=47 then some 0 else
  if x=16 then some 1 else
  none

end MIPStar.Connes.Phase3Small.Oar
