import Deprecated.Connes.Phase3Small.KestrelPayloadBase
import Deprecated.Connes.SquarePrecision
import Deprecated.Connes.Sync.Raw
import Deprecated.Connes.TritAnswer
import Deprecated.Connes.Sail.Lift
import Deprecated.Connes.Narrow.Program
import Deprecated.Connes.Arch.Program

/-! Declarations formerly in `Connes.Phase3Small.KestrelPayload` that no main theorem uses. -/

/-! Payload generated from Kestrel.json. The moved rows and the two selected
representatives are checked against the uncompressed board. -/
namespace MIPStar.Connes.Phase3Small.KestrelPayload
open Weft
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem forces : Forces board 34 :=
  forces_of_reading valid (b := 28) Braid.Frame.canRead (by norm_num)

end MIPStar.Connes.Phase3Small.KestrelPayload
