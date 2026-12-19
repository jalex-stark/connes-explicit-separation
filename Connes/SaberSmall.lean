import Connes.SaberBorrow
import Connes.ShardComplete

/-! SPOOL §3. The 58 × 55 answer game. -/
namespace MIPStar.Connes.Shard.SaberCase

def small := game w sheet Saber.Balance.board 58 55

theorem wins : small.coValue = 1 := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have h := Double.transfer Saber.Balance.valid v.base.nontrivial v.base.involution v.base.central
    (Saber.magic v) (Saber.fits v)
  exact co (w:=w) left_size right_size v.base.nontrivial v.base.central h

theorem at_threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 58 55 (2*r+228) := by
  rw [show 2*r+228 = Double.bits r 59 by unfold Double.bits Double.budget; omega]
  exact result (w:=w) (s:=sheet) (c:=Saber.Balance.board) wins (finite centers layout Saber.Balance.forces h)

#print axioms wins
#print axioms at_threshold
end MIPStar.Connes.Shard.SaberCase
