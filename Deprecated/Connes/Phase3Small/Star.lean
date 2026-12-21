import Deprecated.Connes.Phase3Small.StarBase
import Deprecated.Connes.Phase3Small.StarPayload
import Deprecated.Connes.Phase3Small.Basis

/-! Declarations formerly in `Connes.Phase3Small.Star` that no main theorem uses. -/

/-! Placement and encoding data generated from Star.json by maskgen.py.
All links are checked against the actual Lean board. -/
namespace MIPStar.Connes.Phase3Small.Star
open Square
open Duo (Site site number)
open Double (Roles Reply atSlot code Plan)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

theorem at_threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 52 52 (Weighted.bits .seven r 34) :=
  weighted_of StarPayload.forces h

end MIPStar.Connes.Phase3Small.Star
