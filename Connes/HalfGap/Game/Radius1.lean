import Connes.HalfGap.Base
import Connes.HalfGap.Game.Compared
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Covered
import Connes.HalfGap.Game.Fees1
import Connes.HalfGap.Game.Rate1
import Connes.HalfGap.Game.Reinsert
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Game.Tariff

/-! Rational square root bounds and the last price for inspection 1.
The coefficients were found numerically; every inequality is checked by the kernel. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Prices
open Signal Image Moving Wire.Protocol HS.Fine Finset Real
open Connes.Dinur Connes.Dinur.HalfGapRun
set_option maxHeartbeats 6000000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
open Settlement

def form1 : Settlement.Form :=
  ⟨45123144751/1000000000000,
    7042307253/1000000000000,
    1/128,
    509099605101/500000000000,
    22222223/200000000000,
    73627/62500000,
    14488520129/200000000000,
    44541003/500000000,
    3016541/500000000,
    136522241/1000000000,
    44541003/284130259,
    173955378367/1000000000000⟩

lemma cmin1 : 1+√Settlement.h+√(2*W.s₀/(1-W.s₀)) ≤
    (1-Settlement.cutoff)*form1.c := by
  have h : √Settlement.h ≤ 1408418467/200000000000 := by
    rw [sqrt_le_iff]; norm_num [Settlement.h]
  have t : √(2*W.s₀/(1-W.s₀)) ≤ 11048880647/1000000000000 := by
    rw [sqrt_le_iff]; norm_num [W.s₀]
  exact (add_le_add (add_le_add_right h 1) t).trans (by norm_num [form1,Settlement.cutoff])

theorem form_valid1 : form1.Valid col1 units1 fees1 := by
  constructor
  all_goals first
    | exact cmin1
    | norm_num [form1,units1,fees1,col1,Column.last,Column.alpha,table1,
        Fin.last,Fin.succ,Near,W.s₁,W.s₀,W.totalMix,W.wp,W.wj,W.wi,W.P₀,W.B₀,W.u,sep,
        Settlement.Form.head,Settlement.Form.g,Settlement.Form.t,Settlement.Form.point,
        Settlement.Form.mixed,Settlement.h,Settlement.cutoff]

end MIPStar.GapFormal.HalfGap.Prices
end
