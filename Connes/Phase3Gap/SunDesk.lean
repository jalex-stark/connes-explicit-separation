import Connes.Phase3Gap.SunOffer

namespace MIPStar.Connes.Phase3Gap.DPrice.BoardD
open Phase3Small Square Crown
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem sun_of {r b : ℕ} {C : ℝ}
    (read : Point.Reading Braid.Frame.table C) (hc : 858000 ≤ 68400*C)
    (hb : 9*(68400*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny r)) :
    Duo.Result Double.First.small 61 58 (2*r+b) := by
  apply Double.result Double.First.wins
  change (Double.game Double.First.w old base 61 58).toGame.qValue ≤ _
  rw [← (Double.labels Double.First.w old base 61 58).q_eq,← same]
  exact Phase3Wing.Ray.sound_frame (w:=mask) (s:=sheet) (o:=base) (c:=Braid.Frame.table) (a₀:=95000) (a:=68400)
    (C:=C) (b:=b) (r:=r) (sun (w:=mask) (s:=sheet) (o:=base)
      (c:=Braid.Frame.table) (a:=95000) centers paths priced
    (fun D ht => DPrice.Read.restore_axis D valid price Weft.Equal.valid ht))
    (by norm_num) _ _ read hc hb h

#print axioms sun_of
end MIPStar.Connes.Phase3Gap.DPrice.BoardD
