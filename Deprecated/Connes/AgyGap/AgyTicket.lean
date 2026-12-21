import Connes.Dinur.TicketGame
import Deprecated.Connes.Phase3Obstruction.MeridianResult

/-! Fold65 exclusion for Dinur.SignalTicket. The folded Meridian profile at
r = 123 gives the contradiction used in the seven-bit game at b = 270. -/
namespace MIPStar.Connes.AgyGap.Meridian
open Phase3Obstruction Phase3Obstruction.Meridian
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem folded :
    let t := tiny 123/(2271/1000)
    Fits 6 (161*t) (109*t) (4118/100*t) (4118/100*t)
      ⟨9482*t,2638*t,962*t,2444*t,7402*t,8594*t,8486*t⟩ (44109*t) := by
  norm_num [Fits,Arc.totalRate,Arc.subtotal,Arc.numerals.1,Arc.numerals.2,Arc.fullRate,North.extra,Arc.baseRate,Arc.shearRate,Atlas.rateTip,
    Ledger.load,Ledger.path,tiny,Arc.lampRate,Arc.pairRate,Arc.plainRate,Dawn.Slide.charge,Dawn.Slide.mean,Dawn.Slide.flatMean,
    Dawn.Slide.flatBase,Atlas.first,Atlas.second,Atlas.arm,Atlas.link,Atlas.span,Atlas.commute,Atlas.order,Atlas.fromA,Atlas.fromB,Dawn.Slide.step,Dawn.Slide.bend,Dawn.Slide.toll]
end MIPStar.Connes.AgyGap.Meridian

namespace MIPStar.Connes.AgyGap.FastFoldMeridian
open Phase3Gap Phase3Gap.FastFold Square Crest Crown ConnesSeven Point Phase3Obstruction
noncomputable section
set_option maxHeartbeats 7200000
set_option maxRecDepth 65536
variable {d k : ℕ} {Z : Rect d k} {η : ℝ} {X : Fin 27 → U d} {Y : Fin 27 → U k}

theorem season (n : 0 < size Z) (q : η ≤ size Z*(tiny 123/(2271/1000)))
    (m : ∀ i, Moves Z η (fee i) (X i) (Y i))
    (b : Chisel.Claims fees (first X) (Bound Z η)) : False := by
  have p := tiny_pos 123
  refine Chisel.receive (J:=161) (K:=109) (W:=44109)
    (x:=4118/100) (z:=4118/100) (δ:=tiny 123/(2271/1000))
    (a:=29) (r:=29) (t:=29) (y:=29) (C:=first Y)
    n q (by positivity) b (m 0) (m 1) (m 2) (m 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro _ D raw sh mo fi ba hd ha
  exact Phase3Obstruction.Meridian.raw raw sh mo fi ba hd ha AgyGap.Meridian.folded

theorem growing (s : Attempt Fold65.table Z η) (ht : size Z = 1)
    (q : (455/100)*η ≤ tiny 123) : False := by
  have v : 1/2 ≤ size s.Z+32*η := s.frame.concentrated ht
  have x : 4999/10000 ≤ size s.Z := by
    have e : tiny 123 ≤ 1/1000000000 := by norm_num [tiny]
    linarith only [v,q,e]
  have e := mul_le_mul_of_nonneg_right x (tiny_pos 123).le
  have g := mirror_all s
  exact season (by linarith only [x]) (by linarith only [e,q,s.pos]) g
    (claims s.pos g (gather g (cycles s)))

end
end MIPStar.Connes.AgyGap.FastFoldMeridian
