import Connes.Phase3Gap.PilotScore
import Deprecated.Connes.Phase3Gap.PointScore

/-! Declarations formerly in `Connes.Phase3Gap.PilotScore` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Weft
open Square Weft Crown AltPort Finset Phase3Gap Tradeoff
noncomputable section
variable {n m l t d k r w : ℕ} {C : ℝ} {s : Layout n l t} {c : Board n m}
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem fixed_saber_at (read : Phase3Wing.Ray.Excludes Saber.table C r) (hC : 0 < C)
    (h : 4*C^2*158 ≤ 2^w) :
    Result Saber.table.game 50 29 158 (2*r+w) :=
  fixed_original_at Saber.mass Saber.commuting read hC (by norm_num; exact h)

theorem fixed_smallerLeft_at (read : Phase3Wing.Ray.Excludes Saber.table C r) (hC : 0 < C)
    (h : 32*C^2*157 ≤ 3*2^w) :
    Result Saber39x40.board.game 39 40 157 (2*r+w) :=
  fixed_moved_at Saber39x40.valid left_count left_perfect read hC (by decide)
    (by norm_num; exact h)

theorem fixed_smallerRight_at (read : Phase3Wing.Ray.Excludes Saber.table C r) (hC : 0 < C)
    (h : 32*C^2*157 ≤ 3*2^w) :
    Result Saber.Balance.board.game 40 39 157 (2*r+w) :=
  fixed_moved_at Saber.Balance.valid right_count Saber.Balance.perfect read hC (by decide)
    (by norm_num; exact h)

#print axioms fixed_saber_at
#print axioms fixed_smallerLeft_at
#print axioms fixed_smallerRight_at
end
end MIPStar.Connes.Phase3Weft
