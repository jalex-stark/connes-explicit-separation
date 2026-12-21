import Deprecated.Connes.Phase3Obstruction.ArcStart
import Deprecated.Connes.Phase3Obstruction.LumenTest

/-! Apply the improved charge to the existing Lumen cuts. -/
namespace MIPStar.Connes.Phase3Obstruction.Arc
open Lumen (finish)
open Atlas (Prices Fine)
open Ledger (Shear Motion)
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def Fits (a ε s x y : ℝ) (p : Prices) (β : ℝ) : Prop :=
  1 ≤ a ∧ (10:ℝ)*(2*(7*ε))/(2*3200000000000000000000*tiny 123)^2 +
    totalRate a 15000 46 ε s x y p β/(23944848*tiny 123)^2 < 1

theorem raw {a : ℝ} {d : ℕ} [NeZero d] {B : Base d} {D : CMatrix d} {ε s x y β : ℝ} {p : Prices}
    (u : Accel.Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p) (b : Basic B D β)
    (hd : IsSelfAdjoint D) (ha : hsNorm D = 1) (ok : Fits a ε s x y p β) : False := by
  obtain ⟨P,hp0,hp,hz⟩ := Arc.start (k:=46) (j:=23944848) (e:=3200000000000000000000)
    (q:=23956549) (l:=33) (r:=123) ok.1 u v w f b hd ha (by decide)
    ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by push_cast;exact ok.2⟩
  have h0 := Lumen.Wind.lift hp0
  obtain ⟨_,h1⟩ := Lumen.Wind.shade h0 (m:=2) (j:=42) (z:=18440339303781)
    (f:=35861219903069217621) (w:=24139496) (b:=62370606015396962356) (g:=2736526298577015195787257) rfl
    [1729927021993338506,
     2491288161481113,
     94545754337602,
     18440339303781] (by decide)
  obtain ⟨_,h2⟩ := Lumen.Wind.shade h1 (m:=2) (j:=38) (z:=7813080408755)
    (f:=364475940912189347) (w:=24323840) (b:=988361956239961636) (g:=667165919942372307917) rfl
    [27104311368899319,
     313027905413343,
     33652309578539,
     7813080408755] (by decide)
  obtain ⟨_,h3⟩ := Lumen.Wind.shade h2 (m:=3) (j:=33) (z:=2871624572265)
    (f:=18261952271278007) (w:=24551798) (b:=72586527090949736) (g:=6812114859241524267) rfl
    [1939533366375560,
     59437516626029,
     10415063337778,
     4382198791459,
     2871624572265] (by decide)
  obtain ⟨_,h4⟩ := Lumen.Wind.shade h3 (m:=5) (j:=28) (z:=1439449005245)
    (f:=2274223273596504) (w:=24893313) (b:=17048500847079596) (g:=348126787144628921) rfl
    [436176284394769,
     28321368447026,
     5107699545545,
     2180563861271,
     1439449005245] (by decide)
  obtain ⟨_,h5⟩ := Lumen.Wind.shade h4 (m:=9) (j:=22) (z:=786856616003)
    (f:=453259326854145) (w:=25493900) (b:=4579549060606584) (g:=44630273927056824) rfl
    [109594771264867,
     10109339582290,
     3079043669360,
     1713239402420,
     1292447221457,
     786856616003] (by decide)
  obtain ⟨_,h6⟩ := Lumen.Wind.shade h5 (m:=18) (j:=17) (z:=644313116188)
    (f:=135008530458618) (w:=26746268) (b:=1511769357110492) (g:=9215956430845341) rfl
    [35011340234877,
     4089460994655,
     1402583760237,
     828783191078,
     644313116188] (by decide)
  obtain ⟨_,h7⟩ := Lumen.Wind.shade h6 (m:=25) (j:=11) (z:=306727114231)
    (f:=45991796405807) (w:=28619961) (b:=899180605365616) (g:=2999391757614124) rfl
    [19571792614509,
     3132996940120,
     887989602586,
     476424234049,
     352901995292,
     306727114231] (by decide)
  obtain ⟨_,h8⟩ := Lumen.Wind.shade h7 (m:=25) (j:=5) (z:=183539088435)
    (f:=21419322900713) (w:=30624914) (b:=414796343823804) (g:=1087195188304225) rfl
    [8355627275009,
     1497665841805,
     637394307817,
     420100375587,
     240068367471,
     183539088435] (by decide)
  obtain ⟨Q,hQ,hn,he,ht⟩ := Lumen.Wind.terminal h8 (z:=183780388109) (g:=514411842661729) (b:=206182307389329) (f:=21968757190370) rfl
    [4170902644704,
     774036587275,
     335254274136,
     222931161379,
     183780388109] (by decide)
  obtain ⟨_,_,_,hI⟩ := Lumen.finish (m:=77) (by decide) hp hz (by norm_num [tiny]) hQ hn he ht
  exact Sundial.impossible hI.1 hI.2

end MIPStar.Connes.Phase3Obstruction.Arc
