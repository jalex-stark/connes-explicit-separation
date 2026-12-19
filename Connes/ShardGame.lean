import Connes.ShardBorrow
import Connes.ShardComplete
import Connes.ShardBoard

/-! SHARD §5. The 58 × 58 answer game. -/
namespace MIPStar.Connes.Shard.Borrow

theorem layout : sheet.Valid w Base.board :=
  sheet.validate w Base.board (by decide +kernel) (by decide +kernel) (by decide +kernel)

def small := game w sheet Base.board 58 58

theorem wins : small.coValue = 1 := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have h := Double.transfer Base.valid v.base.nontrivial v.base.involution v.base.central
    (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact co (w:=w) left_size right_size v.base.nontrivial v.base.central h

theorem at_threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 58 58 (2*r+178) := by
  rw [show 2*r+178 = Double.bits r 34 by unfold Double.bits Double.budget; omega]
  exact result (w:=w) (s:=sheet) (c:=Base.board) wins (finite centers layout Base.forces h)

#print axioms wins
#print axioms at_threshold
end MIPStar.Connes.Shard.Borrow
