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

/-! The backward table, center shift and prices for row 0.
The coefficients were found numerically; every inequality is checked by the kernel. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Prices
open Signal Image Moving Wire.Protocol HS.Fine Finset Real
open Connes.Dinur Connes.Dinur.HalfGapRun
set_option maxHeartbeats 6000000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096

def units0 : Invoice :=
  ⟨682729962796417251/1000000000000000000,
    54415599/100000000,
    754639716933123/2000000000000000,
    82721450872221/125000000000000,
    98333642045871/157619618750,
    180381022241823/630478475000,
    2654744000/75657417,
    3461235164474/78809809375,
    113601141762927/630478475000,
    4878273369151/252191390000,
    924719000/25219139⟩

lemma align0 :
    invoice r0 a0 (rate c0.base) (54415599/100000000) (fee c0.base) = units0 := by
  simp only [invoice,units0,rates,fees,r0,a0,c0]
  congr 1 <;> norm_num [Sieve.den,W.P,W.J,W.I,W.A,W.C,W.B,W.ind,W.both,W.F]

def table0 : Fin 17 → ℝ :=
  ![953608481050619/250000000000000,
    3823284970231803/1000000000000000,
    1916208488774901/500000000000000,
    3841857269541371/1000000000000000,
    77032758845993/20000000000000,
    154471885108383/40000000000000,
    3872380724226711/1000000000000000,
    77668896546101/20000000000000,
    3895059241710403/1000000000000000,
    78146254675489/20000000000000,
    3920321217616209/1000000000000000,
    245890074132299/62500000000000,
    789858647414849/200000000000000,
    793161403124533/200000000000000,
    3984318151791741/1000000000000000,
    4005819937381033/1000000000000000,
    403267604964877/100000000000000]

def col0 : HalfGap.Column :=
  ⟨55091737/50000000,
    1848177080737/1000000000000,
    3829483/4000000,
    494359443/1000000000,
    5206284969/1000000000,
    937149411053/1000000000000,
    9677745283473/250000000000,
    1701152713/1000000000,
    17107856285293/1000000000000,
    131127720829875/553543184741209,
    58264347/200000000,
    18350906669/200000000000,
    21579743/500000000,
    137329370639/200000000000,
    268974911127/500000000000,
    11914162241/5000000000,
    35497143381/20000000000,
    120649057387/500000000000,
    table0,
    11550240209307/200000000000⟩

lemma table_price0 : Route.Table col0.r table0 := by
  refine ⟨by norm_num [col0],?_,?_,?_⟩
  · intro x; fin_cases x <;> norm_num [table0]
  · intro x; fin_cases x <;> norm_num [col0,table0,Fin.succ]
  · intro x; fin_cases x <;>
      norm_num [col0,table0,Fin.succ,Fin.castSucc,Fin.castAdd,Fin.castLE,Wire.Protocol.δ]

lemma c_fee0 : 16*(stageFee col0.T)^2/col0.r ≤ units0.c := by
  have a : √col0.T ≤ 1543642590823/1000000000000 := by
    rw [sqrt_le_iff]; norm_num [col0]
  have b : √(sep*Wire.Protocol.δ) ≤ 15000571449/1000000000000 := by
    rw [sqrt_le_iff]; norm_num [sep,Wire.Protocol.δ]
  have h := add_le_add (add_le_add a (mul_le_mul_of_nonneg_left a
    (show 0 ≤ debit by norm_num [debit]))) b
  have t := pow_le_pow_left₀ (stageFee_nn _) h 2
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t (by norm_num))
    (by norm_num [col0])) (by norm_num [units0,col0,debit])

lemma cross0 : CrossBudget book units0.kb col0.B := by
  exact ⟨basic,by norm_num [units0],by norm_num [col0,sep],crossRate0,
    (crossRate0.funds.funds ⟨6,rfl⟩)⟩

lemma prefix0 : PrefixBudget book units0.k col0.T :=
  ⟨basic,by norm_num [units0],by norm_num [units0],prefixRate0,
    (prefixRate0.funds.funds ⟨5,rfl⟩)⟩

lemma rate0 :
    Sector.Rate col0.h col0.μ col0.t col0.lam col0.p (col0.w 0)
      col0.c col0.u col0.l := by
  constructor <;> norm_num [col0,table0,Sector.weight]

lemma valid0 : col0.Valid book units0 := by
  refine ⟨cross0,prefix0,table_price0,rate0,by norm_num [col0],?_,?_,?_,
    ?_,?_,?_,?_,c_fee0,?_⟩
  · constructor <;> norm_num [col0,Wire.Protocol.tangent]
  all_goals norm_num [col0,units0,rho,W.ν,W.ind,W.F,W.both,W.u,earned,
    Wire.Protocol.tangent]

end MIPStar.GapFormal.HalfGap.Prices
end
