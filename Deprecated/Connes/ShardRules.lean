import Connes.ShardRules
import Deprecated.Connes.DuoRules

/-! Declarations formerly in `Connes.ShardRules` that no main theorem uses. -/

/-! SHARD §1. An occurrence of a row can transmit just one bit.
Its representative on the same side always transmits the full answer. -/
namespace MIPStar.Connes.Shard
open Square Double
open Win (sign)
variable {n m : ℕ}

namespace Sheet
variable (s : Sheet n m) (w : Roles) (c : Weft.Play n m)

theorem refine_old {u v : Slot} {a b : I} (h : s.board c u v a b = false) :
    s.p.board c u v a b = false := by
  apply Bool.eq_false_iff.mpr
  intro t
  exact (of_decide_eq_false h) ⟨a,rfl,t⟩

end Sheet
end MIPStar.Connes.Shard
