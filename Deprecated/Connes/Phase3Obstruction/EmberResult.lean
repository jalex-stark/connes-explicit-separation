import Deprecated.Connes.Phase3Obstruction.EmberSix

/-! Shorter heat schedule with the initial and central lamp charges separated. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open Atlas (Prices Fine)
open Ledger (Shear Motion)
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def Fits (ε s x y : ℝ) (p : Prices) (β : ℝ) : Prop :=
  (10:ℝ)*(2*(7*ε))/(2*1600000000000000000000*tiny 124)^2 +
    Dune.Invoice.totalRate 20200 38 ε s x y p β/(2574859*tiny 124)^2 < 1

theorem raw {d : ℕ} [NeZero d] {B : Base d} {D : CMatrix d} {ε s x y β : ℝ} {p : Prices}
    (u : Accel.Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p) (b : Basic B D β)
    (hd : IsSelfAdjoint D) (ha : hsNorm D = 1) (ok : Fits ε s x y p β) : False := by
  obtain ⟨P,hp0,hp,hz⟩ := Dune.Invoice.start (k:=38) (j:=2574859) (e:=1600000000000000000000)
    (q:=2576118) (l:=33) (r:=124) u v w f b hd ha (by decide)
    ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by push_cast;exact ok⟩
  have h0 := Dune.Wind.lift hp0
  obtain ⟨_,h1⟩ := Dune.Wind.shade h0 (m:=2) (j:=35) (z:=23768975474712)
    (f:=28789228984694393820) (w:=2595791) (b:=21046956989888457576) (g:=1368258080067120319886713) rfl
    [583945959426515765,
     690965336476501,
     23768975474712] (by decide)
  obtain ⟨_,h2⟩ := Dune.Wind.shade h1 (m:=2) (j:=32) (z:=8974746423663)
    (f:=349941719544573734) (w:=2615615) (b:=420898875416752224) (g:=535411471971511671381) rfl
    [11593131249012013,
     97728902985771,
     8974746423663] (by decide)
  obtain ⟨_,h3⟩ := Dune.Wind.shade h2 (m:=3) (j:=29) (z:=3096273812733)
    (f:=18564720284683474) (w:=2640128) (b:=47038478345316464) (g:=6529090322536782657) rfl
    [1283026556976963,
     23077043495161,
     3096273812733] (by decide)
  obtain ⟨_,h4⟩ := Dune.Wind.shade h3 (m:=5) (j:=25) (z:=916966841525)
    (f:=1817786657284568) (w:=2676853) (b:=7985799380579744) (g:=349140088715829332) rfl
    [209938737897401,
     9378897133372,
     1984446721331,
     916966841525] (by decide)
  obtain ⟨_,h5⟩ := Dune.Wind.shade h4 (m:=9) (j:=21) (z:=477506553479)
    (f:=313270779730580) (w:=2741436) (b:=2624833693353036) (g:=35131127959193855) rfl
    [66148451887963,
     5301657928909,
     1062193839379,
     477506553479] (by decide)
  obtain ⟨_,h6⟩ := Dune.Wind.shade h5 (m:=18) (j:=16) (z:=294838280635)
    (f:=75238523919380) (w:=2876107) (b:=832245114702636) (g:=6254774090538012) rfl
    [19650343624103,
     2067987453940,
     672483611294,
     385948683514,
     294838280635] (by decide)
  obtain ⟨_,h7⟩ := Dune.Wind.shade h6 (m:=25) (j:=11) (z:=154264994647)
    (f:=24006587823155) (w:=3077591) (b:=420841213908360) (g:=1624868051810496) rfl
    [9863810415792,
     1061179701709,
     348921604649,
     201372674860,
     154264994647] (by decide)
  obtain ⟨_,h8⟩ := Dune.Wind.shade h7 (m:=25) (j:=5) (z:=83087419430)
    (f:=10321378992980) (w:=3293190) (b:=200488214048728) (g:=557653967076269) rfl
    [4075477885063,
     705920323578,
     294915296624,
     192060278414,
     109248722119,
     83087419430] (by decide)
  obtain ⟨Q,hQ,hn,he,ht⟩ := Dune.Wind.terminal h8 (z:=83083995817) (g:=246117418374880) (b:=96525947153681) (f:=10338228563642) rfl
    [1954657270461,
     357624390676,
     153582207634,
     101418197190,
     83083995817] (by decide)
  obtain ⟨_,_,_,hI⟩ := Ray.finish (m:=79) (by decide) hp hz (by norm_num [tiny]) hQ hn he ht
  exact Ember.impossible hI.1 hI.2

#print axioms raw
end MIPStar.Connes.Phase3Obstruction.Ember
