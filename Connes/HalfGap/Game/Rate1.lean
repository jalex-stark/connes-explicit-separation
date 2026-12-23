import Connes.HalfGap.Base
import Connes.HalfGap.Game.Abstention
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Covered
import Connes.HalfGap.Game.Crossing
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Prices
import Connes.HalfGap.Game.Reinsert
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Transfer
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! The backward table, center shift and prices for row 1.
The coefficients were found numerically; every inequality is checked by the kernel. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Prices
open Signal Image Moving Wire.Protocol HS.Fine Finset Real
open Connes.Dinur Connes.Dinur.HalfGapRun
set_option maxHeartbeats 6000000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096

def units1 : Invoice :=
  ⟨85720261398188497/125000000000000000,
    11510289/6250000,
    415677938299533/312500000000000,
    1693897097148837/625000000000000,
    374812574388087/1192913436250,
    687547759958631/4771653745000,
    26547440000/954330749,
    14886485573272/596456718125,
    433006807352119/4771653745000,
    1912789964007/238582687250,
    27741570000/954330749⟩

lemma align1 :
    invoice r1 a1 (rate c1.base) (11510289/6250000) (fee c1.base) = units1 := by
  simp only [invoice,units1,rates,fees,r1,a1,c1]
  congr 1 <;> norm_num [Sieve.den,W.P,W.J,W.I,W.A,W.C,W.B,W.ind,W.both,W.F]

def table1 : Fin 17 → ℝ :=
  ![3826980358773061/1000000000000000,
    958995438215483/250000000000000,
    3845277235622719/1000000000000000,
    3854896333729611/1000000000000000,
    966218478064169/250000000000000,
    242203227581181/62500000000000,
    971520007069591/250000000000000,
    3897421309367667/1000000000000000,
    3909353693290811/1000000000000000,
    3921977827121709/1000000000000000,
    245964194273071/62500000000000,
    3949885102690681/1000000000000000,
    3965617236120593/1000000000000000,
    3983034586109177/1000000000000000,
    4002842539372863/1000000000000000,
    402648043104207/100000000000000,
    4058273582199251/1000000000000000]

def col1 : HalfGap.Column :=
  ⟨3267191/3125000,
    1863086155199/1000000000000,
    961860987/1000000000,
    249856391/500000000,
    910107277/250000000,
    94675923993/100000000000,
    30674699344571/1000000000000,
    847985961/500000000,
    13519955400219/1000000000000,
    87828488583957/367904927743564,
    146086839/500000000,
    10505074627/125000000000,
    43233443/1000000000,
    683676984791/1000000000000,
    536410854981/1000000000000,
    237686697/200000000,
    421111891/625000000,
    60192684383/250000000000,
    table1,
    45639479864549/1000000000000⟩

lemma table_price1 : Route.Table col1.r table1 := by
  refine ⟨by norm_num [col1],?_,?_,?_⟩
  · intro x; fin_cases x <;> norm_num [table1]
  · intro x; fin_cases x <;> norm_num [col1,table1,Fin.succ]
  · intro x; fin_cases x <;>
      norm_num [col1,table1,Fin.succ,Fin.castSucc,Fin.castAdd,Fin.castLE,Wire.Protocol.δ]

lemma c_fee1 : 16*(stageFee col1.T)^2/col1.r ≤ units1.c := by
  have a : √col1.T ≤ 545076482019/500000000000 := by
    rw [sqrt_le_iff]; norm_num [col1]
  have b : √(sep*Wire.Protocol.δ) ≤ 15000571449/1000000000000 := by
    rw [sqrt_le_iff]; norm_num [sep,Wire.Protocol.δ]
  have h := add_le_add (add_le_add a (mul_le_mul_of_nonneg_left a
    (show 0 ≤ debit by norm_num [debit]))) b
  have t := pow_le_pow_left₀ (stageFee_nn _) h 2
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t (by norm_num))
    (by norm_num [col1])) (by norm_num [units1,col1,debit])

lemma cross1 : CrossBudget book units1.kb col1.B := by
  exact ⟨basic,by norm_num [units1],by norm_num [col1,sep],crossRate1,
    (crossRate1.funds.funds ⟨11,rfl⟩)⟩

lemma prefix1 : PrefixBudget book units1.k col1.T :=
  ⟨basic,by norm_num [units1],by norm_num [units1],prefixRate1,
    (prefixRate1.funds.funds ⟨10,rfl⟩)⟩

lemma rate1 :
    Sector.Rate col1.h col1.μ col1.t col1.lam col1.p (col1.w 0)
      col1.c col1.u col1.l := by
  constructor <;> norm_num [col1,table1,Sector.weight]

lemma valid1 : col1.Valid book units1 := by
  refine ⟨cross1,prefix1,table_price1,rate1,by norm_num [col1],?_,?_,?_,
    ?_,?_,?_,?_,c_fee1,?_⟩
  · constructor <;> norm_num [col1,Wire.Protocol.tangent]
  all_goals norm_num [col1,units1,rho,W.ν,W.ind,W.F,W.both,W.u,earned,
    Wire.Protocol.tangent]

end MIPStar.GapFormal.HalfGap.Prices
end
