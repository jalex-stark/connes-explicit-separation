import Connes.Phase3Gap.PointScore
import Deprecated.Connes.Phase3Gap.PointTransport
import Deprecated.Connes.Phase3Weft.Specialize

/-! Declarations formerly in `Connes.Phase3Gap.PointScore` that no main theorem uses. -/

/-! Use the same energy extraction with the direct four-generator
endpoint. All tests and sample counts are inherited from the tables. -/
namespace MIPStar.Connes.Phase3Weft
open Square Weft Crown AltPort Finset Phase3Gap Tradeoff
noncomputable section
variable {n m l t d k r w : ℕ} {C : ℝ} {s : Layout n l t} {c : Board n m}
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem point_fold_at (read : Point.Reading Fold65.table C) (hC : 0 < C)
    (h : 4*C^2*238 ≤ 2^w) (deny : ¬ Point.Witness (tiny r)) :
    Result Fold65.table.game 65 45 238 (2*r+w) :=
  point_original_at Fold65.mass Fold65.commuting read hC (by norm_num; exact h) deny

theorem point_braid_at (read : Point.Reading Braid.Frame.table C) (hC : 0 < C)
    (h : 4*C^2*165 ≤ 2^w) (deny : ¬ Point.Witness (tiny r)) :
    Result Braid.Frame.table.game 51 31 165 (2*r+w) :=
  point_original_at Braid.Frame.mass Braid.Frame.commuting read hC (by norm_num; exact h) deny

theorem point_equal_at (read : Point.Reading Braid.Frame.table C) (hC : 0 < C)
    (h : 32*C^2*164 ≤ 3*2^w) (deny : ¬ Point.Witness (tiny r)) :
    Result Weft.Equal.board.game 41 41 164 (2*r+w) :=
  point_moved_at Weft.Equal.valid equal_count Weft.Equal.perfect read hC (by decide)
    (by norm_num; exact h) deny

#print axioms point_fold_at
#print axioms point_braid_at
#print axioms point_equal_at
end
end MIPStar.Connes.Phase3Weft
