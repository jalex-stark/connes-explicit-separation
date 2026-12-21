import Connes.Phase3Small.Lark
import Deprecated.Connes.Phase3Small.RelayResult
import Deprecated.Connes.Phase3Small.LarkPayload

/-! Declarations formerly in `Connes.Phase3Small.Lark` that no main theorem uses. -/

/-! Placement and encoding data generated from Lark.json by maskgen.py.
All links are checked against the actual Lean board. -/
namespace MIPStar.Connes.Phase3Small.Lark
open Square
open Duo (Site site number)
open Double (Roles Reply atSlot code Plan)
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384

theorem fits : Fits centers .seven := by decide +kernel

theorem weighted_of {r b : ℕ} (f : Weft.Forces LarkPayload.board b)
    (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 50 51 (Weighted.bits .seven r b) :=
  Relay.code centers paths fits layout f h wins

theorem at_threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 50 51 (Weighted.bits .seven r 34) :=
  weighted_of LarkPayload.forces h

#print axioms fits
#print axioms weighted_of
#print axioms at_threshold
end MIPStar.Connes.Phase3Small.Lark
