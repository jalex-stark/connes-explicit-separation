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

#print axioms wins
end MIPStar.Connes.Shard.Borrow
