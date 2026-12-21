import Deprecated.Connes.Phase3Small.PearlPayloadBase
import Deprecated.Connes.BlockBias.Read
import Deprecated.Connes.Sail.Pulse

/-! Declarations formerly in `Connes.Phase3Small.PearlPayload` that no main theorem uses. -/

/-! Payload generated from Pearl.json. The moved rows and the two selected
representatives are checked against the uncompressed board. -/
namespace MIPStar.Connes.Phase3Small.PearlPayload
open Weft
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem forces : Forces board 59 :=
  Saber.forces_of_reading valid (b := 53) Saber.canRead (by norm_num)

end MIPStar.Connes.Phase3Small.PearlPayload
