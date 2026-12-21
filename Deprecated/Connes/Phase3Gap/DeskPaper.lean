import Deprecated.Connes.Phase3Gap.DeskGame
import Connes.Phase3Gap.RushReader
import Deprecated.Connes.Phase3Gap.NewForce
import Deprecated.Connes.Phase3Gap.Minor

/-! Apply the exact pricing while keeping the original game table. -/
namespace MIPStar.Connes.Phase3Gap.DPrice.BoardD
open Phase3Small Square Crown
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem paper_of {r b : ℕ} {C : ℝ}
    (read : Tide.Reading Braid.Frame.table C) (hc : 858000 ≤ 95000*C)
    (hb : 9*(95000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Witness (tiny r)) :
    Duo.Result Double.First.small 61 58 (2*r+b) := by
  apply Double.result Double.First.wins
  change (Double.game Double.First.w old base 61 58).toGame.qValue ≤ _
  rw [← (Double.labels Double.First.w old base 61 58).q_eq,← same]
  exact DPrice.sound_frame (w:=mask) (s:=sheet) (o:=base) centers paths priced
    (fun D ht => DPrice.Read.restore_axis D valid price Weft.Equal.valid ht)
    _ _ read hc hb h

end MIPStar.Connes.Phase3Gap.DPrice.BoardD
