import Connes.HalfGap.Base
import Connes.HalfGap.Game.Compared
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Covered
import Connes.HalfGap.Game.Fees0
import Connes.HalfGap.Game.Rate0
import Connes.HalfGap.Game.Reinsert
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Game.Tariff

/-! Rational square root bounds and the last price for inspection 0.
The coefficients were found numerically; every inequality is checked by the kernel. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Prices
open Signal Image Moving Wire.Protocol HS.Fine Finset Real
open Connes.Dinur Connes.Dinur.HalfGapRun
set_option maxHeartbeats 6000000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
open Settlement

def form0 : Settlement.Form :=
  ⟨46322857167/1000000000000,
    7042307253/1000000000000,
    1/128,
    509099605101/500000000000,
    111238661/1000000000000,
    704017/500000000,
    42249805841/500000000000,
    22247521/200000000,
    5055893/1000000000,
    98376087/1000000000,
    111237605/3491173686,
    32692477183/200000000000⟩

lemma cmin0 : 1+√Settlement.h+√(2*W.s₀/(1-W.s₀)) ≤
    (1-Settlement.cutoff)*form0.c := by
  have h : √Settlement.h ≤ 1408418467/200000000000 := by
    rw [sqrt_le_iff]; norm_num [Settlement.h]
  have t : √(2*W.s₀/(1-W.s₀)) ≤ 11048880647/1000000000000 := by
    rw [sqrt_le_iff]; norm_num [W.s₀]
  exact (add_le_add (add_le_add_right h 1) t).trans (by norm_num [form0,Settlement.cutoff])

theorem form_valid0 : form0.Valid col0 units0 fees0 := by
  constructor
  all_goals first
    | exact cmin0
    | norm_num [form0,units0,fees0,col0,Column.last,Column.alpha,table0,
        Fin.last,Fin.succ,Near,W.s₁,W.s₀,W.totalMix,W.wp,W.wj,W.wi,W.P₀,W.B₀,W.u,sep,
        Settlement.Form.head,Settlement.Form.g,Settlement.Form.t,Settlement.Form.point,
        Settlement.Form.mixed,Settlement.h,Settlement.cutoff]

end MIPStar.GapFormal.HalfGap.Prices
end
