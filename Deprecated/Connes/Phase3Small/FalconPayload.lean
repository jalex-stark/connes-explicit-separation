import Connes.Phase3Small.FalconPayload

/-! Declarations formerly in `Connes.Phase3Small.FalconPayload` that no main theorem uses. -/

/-! Payload generated from Falcon.json. The moved rows and the two selected
representatives are checked against the uncompressed board. -/
namespace MIPStar.Connes.Phase3Small.FalconPayload
open Weft
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem forces : Forces board 34 :=
  forces_of_reading valid (b := 28) Braid.Frame.canRead (by norm_num)

#print axioms forces
end MIPStar.Connes.Phase3Small.FalconPayload
