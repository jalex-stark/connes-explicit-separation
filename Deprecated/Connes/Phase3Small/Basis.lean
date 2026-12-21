import Connes.Phase3Small.Basis
import Deprecated.Connes.Phase3Small.Schedule

/-! Declarations formerly in `Connes.Phase3Small.Basis` that no main theorem uses. -/

/-! Changing the two local tests of a complete answer can reduce the
number of indirect comparisons. The equivalence relations on reports
are checked explicitly, so this leaves the game exactly unchanged. -/
namespace MIPStar.Connes.Phase3Small
open Square
open Double (Readout Test)
open Shard (Sheet)

namespace Basis
variable {w : Frame} {τ : Tier} {n m l t : ℕ} {s : Sheet n m} {o : Weft.Play n m}

def defaultBasis (z : w.Centers) : Basis w .general where
  frame := w
  roles := rfl
  left _ _ _ := Iff.rfl
  right _ _ _ := Iff.rfl
  centers := z
  fits := always z

variable (q : Basis w τ)

end Basis
end MIPStar.Connes.Phase3Small
