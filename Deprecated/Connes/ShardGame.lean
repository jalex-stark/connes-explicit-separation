import Connes.ShardGame
import Deprecated.Connes.ShardRules
import Deprecated.Connes.SquarePrecision
import Deprecated.Connes.DuoEncode
import Deprecated.Connes.DuoData
import Deprecated.Connes.Sync.Raw
import Deprecated.Connes.TritAnswer
import Deprecated.Connes.WideStripe
import Deprecated.Connes.Sail.Lift
import Deprecated.Connes.Narrow.Program
import Deprecated.Connes.Arch.Program
import Deprecated.Connes.MuxMain
import Deprecated.Connes.Binary.Main

/-! Declarations formerly in `Connes.ShardGame` that no main theorem uses. -/

/-! SHARD §5. The 58 × 58 answer game. -/
namespace MIPStar.Connes.Shard.Borrow

theorem at_threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 58 58 (2*r+178) := by
  rw [show 2*r+178 = Double.bits r 34 by unfold Double.bits Double.budget; omega]
  exact result (w:=w) (s:=sheet) (c:=Base.board) wins (finite centers layout Base.forces h)

end MIPStar.Connes.Shard.Borrow
