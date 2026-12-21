import Connes.Phase3Small.Flint
import Deprecated.Connes.Phase3Small.Sharp
import Deprecated.Connes.Phase3Small.FlintPayload

/-! Declarations formerly in `Connes.Phase3Small.Flint` that no main theorem uses. -/

/-! Placement and encoding data generated from Flint.json by emit.py.
All links are checked against the actual Lean board. -/
namespace MIPStar.Connes.Phase3Small.Flint
open Square
open Duo (Site site number)
open Double (Roles Reply atSlot code Plan)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

theorem at_threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 51 53 (2*r+146) := by
  rw [show 2*r+146 = Sharp.bits r 34 by unfold Sharp.bits Sharp.budget; omega]
  exact Sharp.code centers layout FlintPayload.forces h wins

#print axioms at_threshold
end MIPStar.Connes.Phase3Small.Flint
