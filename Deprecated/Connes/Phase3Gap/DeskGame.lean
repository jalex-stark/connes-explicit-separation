import Connes.Phase3Gap.DeskGame
import Deprecated.Connes.Phase3Gap.DeskBound
import Deprecated.Connes.SaberSmall
import Deprecated.Connes.ShardGame

/-! Declarations formerly in `Connes.Phase3Gap.DeskGame` that no main theorem uses. -/

open MIPStar.Connes.Phase3Small

/-! A new choice of centers and cost accounting for the original D.
Both complete reports are retained at every site. Only the rejection
proof groups the copied answers by a single bit. -/
namespace MIPStar.Connes.Phase3Gap.DPrice.BoardD
open Square
open Duo (Site site number)
open Double (Slot)
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

theorem price : DPrice.Supports (w:=mask) centers sheet Weft.Equal.plan Braid.Frame.table :=
  by decide +kernel

end MIPStar.Connes.Phase3Gap.DPrice.BoardD
