import Connes.HalfGap.Base
import Connes.HalfGap.Game.Covered
import Connes.HalfGap.Game.Incidence
import Connes.HalfGap.Game.Pencil1
import Connes.HalfGap.Game.Prices
import Connes.HalfGap.Game.Rate1
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Game.Tariff

/-! The two centers and the Rill and Firth prices for row 1.
The coefficients were found numerically; every inequality is checked by the kernel. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Prices
open Signal Image Moving Wire.Protocol HS.Fine Finset Real
open Connes.Dinur Connes.Dinur.HalfGapRun
set_option maxHeartbeats 6000000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
open Exterior

def fees1 : Exterior.Rates :=
  ⟨⟨91849739/50000000,1005958014631/1000000000000,836994777/1000000000⟩,
    ⟨149928453/50000000,42620868059/31250000000,44946355106919627/27485690600000000⟩,
    88068874713/124911931125287,
    1000000003/1000000000,
    1292511951/24998707488049,
    37471386318973209/27485690600000000,
    1191733059/1000000000,
    141873657419/100000000000,
    4468539599/1000000000000,
    16384000000000/729715252149,
    284130259/1000000000,
    131489692036687/500000000000,
    55485024856197/250000000000,
    156410053867/500000000,
    1008609111/1000000000,
    54466933/25000000,
    226004607/125000000⟩

lemma mixed1 :
    Approved fees1.D true W.s₁ (col1.M-1) fees1.σ fees1.k := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> norm_num [coefficient,fees1,W.s₁]
  · norm_num [fees1]
  · norm_num [col1]
  · have h := Exterior.High.scalar
    norm_num [fees1,col1] at h ⊢
    exact h
  all_goals norm_num [fees1,W.s₁,col1,tiltedH,coefficient]

lemma lines1 :
    Approved fees1.P false W.s₀ 0 fees1.ρ fees1.l := by
  refine ⟨?_,?_,le_rfl,?_,by simp,?_,?_⟩
  · constructor <;> norm_num [coefficient,fees1,W.s₀]
  · norm_num [fees1]
  · have h := Moving.midpoint (t:=fees1.P.t) (by norm_num [fees1])
    norm_num [fees1,Moving.mid] at h ⊢
    exact h
  all_goals norm_num [fees1,W.s₀,tiltedH,coefficient]

lemma fees_valid1 : fees1.Valid col1 units1 book := by
  constructor
  · exact mixed1
  · exact lines1
  all_goals first
    | exact move1.funds ⟨8,rfl⟩
    | exact sum1.funds ⟨9,rfl⟩
    | exact shield1.funds ⟨7,rfl⟩
    | norm_num [fees1,units1,col1,Exterior.Rates.common,Exterior.Rates.first,
        Exterior.Rates.inner,Exterior.Rates.second,Tariff.first,Tariff.second,
        W.wp,W.wj,W.wi,W.P₀,W.B₀]

end MIPStar.GapFormal.HalfGap.Prices
end
