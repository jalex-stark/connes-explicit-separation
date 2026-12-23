import Connes.HalfGap.Base
import Connes.HalfGap.Game.Covered
import Connes.HalfGap.Game.Incidence
import Connes.HalfGap.Game.Pencil0
import Connes.HalfGap.Game.Prices
import Connes.HalfGap.Game.Rate0
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Game.Tariff

/-! The two centers and the Rill and Firth prices for row 0.
The coefficients were found numerically; every inequality is checked by the kernel. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Prices
open Signal Image Moving Wire.Protocol HS.Fine Finset Real
open Connes.Dinur Connes.Dinur.HalfGapRun
set_option maxHeartbeats 6000000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
open Exterior

def fees0 : Exterior.Rates :=
  ⟨⟨434043751/100000000,1062023290233/1000000000000,3289414969/1000000000⟩,
    ⟨15,864882107461/200000000000,630/59⟩,
    410921137863/499589078862137,
    1051022541/1000000000,
    1844829689/31248155170311,
    255/59,
    2387848467/1000000000,
    664510582299/500000000000,
    4973128129/1000000000000,
    6553600000000/364481136543,
    1745586843/1000000000,
    288161847712513/1000000000000,
    418573705598251/500000000000,
    310395654267/500000000,
    1037810469/500000000,
    4463460581/1000000000,
    463890583/125000000⟩

lemma mixed0 :
    Approved fees0.D true W.s₁ (col0.M-1) fees0.σ fees0.k := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> norm_num [coefficient,fees0,W.s₁]
  · norm_num [fees0]
  · norm_num [col0]
  · have h := Exterior.Low.scalar
    norm_num [fees0,col0] at h ⊢
    exact h
  all_goals norm_num [fees0,W.s₁,col0,tiltedH,coefficient]

lemma lines0 :
    Approved fees0.P false W.s₀ 0 fees0.ρ fees0.l := by
  refine ⟨?_,?_,le_rfl,?_,by simp,?_,?_⟩
  · constructor <;> norm_num [coefficient,fees0,W.s₀]
  · norm_num [fees0]
  · have h := Moving.midpoint (t:=fees0.P.t) (by norm_num [fees0])
    norm_num [fees0,Moving.mid] at h ⊢
    exact h
  all_goals norm_num [fees0,W.s₀,tiltedH,coefficient]

lemma fees_valid0 : fees0.Valid col0 units0 book := by
  constructor
  · exact mixed0
  · exact lines0
  all_goals first
    | exact move0.funds ⟨3,rfl⟩
    | exact sum0.funds ⟨4,rfl⟩
    | exact shield0.funds ⟨2,rfl⟩
    | norm_num [fees0,units0,col0,Exterior.Rates.common,Exterior.Rates.first,
        Exterior.Rates.inner,Exterior.Rates.second,Tariff.first,Tariff.second,
        W.wp,W.wj,W.wi,W.P₀,W.B₀]

end MIPStar.GapFormal.HalfGap.Prices
end
