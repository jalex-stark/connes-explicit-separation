import Deprecated.Connes.Phase3Weft.Exact
import Deprecated.Connes.Phase3Weft.Tables

/-! Score each of the six concrete games given a reading implication.
The board size, exact mass and commuting proofs are already discharged. -/
namespace MIPStar.Connes.Phase3Weft
open Square Weft Tradeoff Crown
variable {r w : ℕ} {C : ℝ}
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem fold_at (read : ExactReading Fold65.table C) (hC : 0 < C)
    (h : 4*C^2*238 ≤ 2^w) (deny : ¬ Witness (tiny r)) :
    Result Fold65.table.game 65 45 238 (2*r+w) :=
  original_at Fold65.mass Fold65.commuting read hC (by norm_num; exact h) deny

theorem braid_at (read : ExactReading Braid.Frame.table C) (hC : 0 < C)
    (h : 4*C^2*165 ≤ 2^w) (deny : ¬ Witness (tiny r)) :
    Result Braid.Frame.table.game 51 31 165 (2*r+w) :=
  original_at Braid.Frame.mass Braid.Frame.commuting read hC (by norm_num; exact h) deny

theorem saber_at (read : ExactReading Saber.table C) (hC : 0 < C)
    (h : 4*C^2*158 ≤ 2^w) (deny : ¬ Witness (tiny r)) :
    Result Saber.table.game 50 29 158 (2*r+w) :=
  original_at Saber.mass Saber.commuting read hC (by norm_num; exact h) deny

theorem equal_at (read : ExactReading Braid.Frame.table C) (hC : 0 < C)
    (h : 32*C^2*164 ≤ 3*2^w) (deny : ¬ Witness (tiny r)) :
    Result Weft.Equal.board.game 41 41 164 (2*r+w) :=
  moved_at Weft.Equal.valid equal_count Weft.Equal.perfect read hC (by decide)
    (by norm_num; exact h) deny

theorem smallerLeft_at (read : ExactReading Saber.table C) (hC : 0 < C)
    (h : 32*C^2*157 ≤ 3*2^w) (deny : ¬ Witness (tiny r)) :
    Result Saber39x40.board.game 39 40 157 (2*r+w) :=
  moved_at Saber39x40.valid left_count left_perfect read hC (by decide)
    (by norm_num; exact h) deny

theorem smallerRight_at (read : ExactReading Saber.table C) (hC : 0 < C)
    (h : 32*C^2*157 ≤ 3*2^w) (deny : ¬ Witness (tiny r)) :
    Result Saber.Balance.board.game 40 39 157 (2*r+w) :=
  moved_at Saber.Balance.valid right_count Saber.Balance.perfect read hC (by decide)
    (by norm_num; exact h) deny

#print axioms fold_at
#print axioms braid_at
#print axioms saber_at
#print axioms equal_at
#print axioms smallerLeft_at
#print axioms smallerRight_at
end MIPStar.Connes.Phase3Weft
