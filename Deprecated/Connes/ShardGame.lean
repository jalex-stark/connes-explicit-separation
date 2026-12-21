import Connes.ShardGame

/-! Declarations formerly in `Connes.ShardGame` that no main theorem uses. -/

/-! SHARD §5. The 58 × 58 answer game. -/
namespace MIPStar.Connes.Shard.Borrow

theorem at_threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 58 58 (2*r+178) := by
  rw [show 2*r+178 = Double.bits r 34 by unfold Double.bits Double.budget; omega]
  exact result (w:=w) (s:=sheet) (c:=Base.board) wins (finite centers layout Base.forces h)

#print axioms at_threshold
end MIPStar.Connes.Shard.Borrow
