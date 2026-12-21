import Connes.Phase3Small.KestrelPayload

/-! Declarations formerly in `Connes.Phase3Small.KestrelPayload` that no main theorem uses. -/

/-! Payload generated from Kestrel.json. The moved rows and the two selected
representatives are checked against the uncompressed board. -/
namespace MIPStar.Connes.Phase3Small.KestrelPayload
open Weft
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem forces : Forces board 34 :=
  forces_of_reading valid (b := 28) Braid.Frame.canRead (by norm_num)

#print axioms forces
end MIPStar.Connes.Phase3Small.KestrelPayload
