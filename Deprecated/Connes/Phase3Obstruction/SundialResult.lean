import Deprecated.Connes.Phase3Obstruction.SundialTerminal

/-! Reuse the first eight Solar cuts. The final projection has tighter
measured errors for the six nested central commutators. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open Atlas (Prices Fine)
open Ledger (Shear Motion)
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def Fits (ε s x y : ℝ) (p : Prices) (β : ℝ) : Prop :=
  (10:ℝ)*(2*(7*ε))/(2*1600000000000000000000*tiny 123)^2 +
    Solar.Invoice.totalRate 15000 42 ε s x y p β/(17918414*tiny 123)^2 < 1

theorem raw {d : ℕ} [NeZero d] {B : Base d} {D : CMatrix d} {ε s x y β : ℝ} {p : Prices}
    (u : Accel.Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p) (b : Basic B D β)
    (hd : IsSelfAdjoint D) (ha : hsNorm D = 1) (ok : Fits ε s x y p β) : False := by
  obtain ⟨P,hp0,hp,hz⟩ := Solar.Invoice.start (k:=42) (j:=17918414) (e:=1600000000000000000000)
    (q:=17927170) (l:=33) (r:=123) u v w f b hd ha (by decide)
    ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by push_cast;exact ok⟩
  have h0 := Solar.Wind.lift hp0
  obtain ⟨_,h1⟩ := Solar.Wind.shade h0 (m:=2) (j:=38) (z:=9509108726686)
    (f:=18209418073737909503) (w:=18064073) (b:=38157408784561647860) (g:=1368266635385564272197120) rfl
    [1058172631091809737,
     1685512903546048,
     67273179413100,
     9509108726686] (by decide)
  obtain ⟨_,h2⟩ := Solar.Wind.shade h1 (m:=2) (j:=34) (z:=4221112642799)
    (f:=190890259309165566) (w:=18202021) (b:=430385330720179960) (g:=338734171192965478067) rfl
    [11814153915918748,
     126413559228446,
     13080880930516,
     4221112642799] (by decide)
  obtain ⟨_,h3⟩ := Solar.Wind.shade h2 (m:=3) (j:=30) (z:=2260847014382)
    (f:=11732893888563604) (w:=18372607) (b:=45492561500613160) (g:=3571530196001276966) rfl
    [1214222968587399,
     40682490853610,
     7454528761601,
     2260847014382] (by decide)
  obtain ⟨_,h4⟩ := Solar.Wind.shade h3 (m:=5) (j:=26) (z:=1423089051486)
    (f:=1806937717981720) (w:=18628169) (b:=8267102023724524) (g:=222290967522209182) rfl
    [213855164866024,
     12129919261430,
     2893971423205,
     1423089051486] (by decide)
  obtain ⟨_,h5⟩ := Solar.Wind.shade h4 (m:=9) (j:=21) (z:=570037146445)
    (f:=343429547777464) (w:=19077600) (b:=3462636068607332) (g:=35367455264005359) rfl
    [84506205350259,
     7679136482660,
     2321311588578,
     904405824440,
     570037146445] (by decide)
  obtain ⟨_,h6⟩ := Solar.Wind.shade h5 (m:=18) (j:=16) (z:=482321951801)
    (f:=101646765446784) (w:=20014773) (b:=1137591196671288) (g:=6978547892624911) rfl
    [26363187275448,
     3069751348991,
     1051200180660,
     620658924659,
     482321951801] (by decide)
  obtain ⟨_,h7⟩ := Solar.Wind.shade h6 (m:=25) (j:=11) (z:=253873638556)
    (f:=36092763333945) (w:=21416895) (b:=631782477333324) (g:=2231758904509113) rfl
    [14690633030414,
     1659631906399,
     559737070002,
     327947952744,
     253873638556] (by decide)
  obtain ⟨_,h8⟩ := Solar.Wind.shade h7 (m:=25) (j:=5) (z:=137434547769)
    (f:=16365550483226) (w:=22917242) (b:=316439606609388) (g:=847598022172596) rfl
    [6403133444144,
     1134108438233,
     479774025596,
     315254661693,
     179893781567,
     137434547769] (by decide)
  obtain ⟨Q,hQ,hn,he,ht⟩ := terminal h8 (z:=137605152294) (g:=391833872507632) (b:=155604990974858) (f:=20676476918721) rfl
    [3153814659345,
     582241501837,
     251520208270,
     167028886281,
     137605152294] (by decide)
  obtain ⟨_,_,_,hI⟩ := finish (m:=77) (by decide) hp hz (by norm_num [tiny]) hQ hn he ht
  exact impossible hI.1 hI.2

#print axioms raw
end MIPStar.Connes.Phase3Obstruction.Sundial
