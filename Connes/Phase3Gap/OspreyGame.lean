import Connes.Phase3Gap.OspreyTransport
import Connes.Phase3Gap.OspreyDeliver
import Connes.Phase3Gap.OspreyRead
import Connes.Phase3Gap.DeskGame

namespace MIPStar.Connes.Phase3Gap.Osprey
open Phase3Small Phase3Wing Square Crown Weft
open DPrice.BoardD
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
set_option maxHeartbeats 14000000 in
theorem accepted : Supports (w:=mask) centers sheet Weft.Equal.plan Braid.Frame.table := by
  decide +kernel

theorem offer :
    Ray.DoubleOffer mask (sheet.board base) Braid.Frame.table 74000 := by
  intro d k T δ v p hd deep ht he
  obtain ⟨q⟩ := Sector.peak (DPrice.inner (w:=mask.p) p hd centers DPrice.BoardD.priced).ρ
  obtain ⟨l⟩ := Ray.transfer_exists (DPrice.inner (w:=mask.p) p hd centers DPrice.BoardD.priced) q
    (fine (w:=mask) centers p hd DPrice.BoardD.priced) ht (by linarith only [he,hd])
  exact Read.restore_axis (deliver (w:=mask) p hd deep centers paths DPrice.BoardD.priced q l)
    valid accepted Weft.Equal.valid l.norm

theorem paper_at {r b : ℕ} {C : ℝ}
    (read : Ray.Excludes Braid.Frame.table C r) (hc : 858000 ≤ 53280*C)
    (small : tiny r ≤ 1/100) (hb : 9*(53280*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result Double.First.small 61 58 (2*r+b) := by
  apply Double.result Double.First.wins
  change (Double.game Double.First.w old base 61 58).toGame.qValue ≤ _
  rw [← (Double.labels Double.First.w old base 61 58).q_eq,← same]
  exact Ray.double_frame (w:=mask) (s:=sheet) (o:=base) (c:=Braid.Frame.table)
    (a₀:=74000) (a:=53280) (C:=C) (b:=b) (r:=r)
    offer (by norm_num) _ _ read hc small hb

#print axioms accepted
#print axioms offer
#print axioms paper_at
end MIPStar.Connes.Phase3Gap.Osprey
