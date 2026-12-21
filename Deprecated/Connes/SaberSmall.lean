import Connes.SaberSmall
import Deprecated.Connes.SaberBorrow
import Deprecated.Connes.MuxMain
import Deprecated.Connes.Binary.Main

/-! Declarations formerly in `Connes.SaberSmall` that no main theorem uses. -/

/-! SPOOL §3. The 58 × 55 answer game. -/
namespace MIPStar.Connes.Shard.SaberCase

theorem at_threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 58 55 (2*r+228) := by
  rw [show 2*r+228 = Double.bits r 59 by unfold Double.bits Double.budget; omega]
  exact result (w:=w) (s:=sheet) (c:=Saber.Balance.board) wins (finite centers layout Saber.Balance.forces h)

end MIPStar.Connes.Shard.SaberCase
