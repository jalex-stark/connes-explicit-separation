import Connes.Phase3Obstruction.FlintResult
import Deprecated.Connes.Phase3Obstruction.CompassPick
import Deprecated.Connes.Phase3Obstruction.FlintShift

/-! Retune the initial pair of allowances in CompassResult and recalculate the terminal projection schedule. -/
namespace MIPStar.Connes.Phase3Obstruction.Beacon
open Atlas (Prices Fine)
open Compass (totalRate)
open Ledger (Shear Motion)
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def Fits (ε s x y : ℝ) (p : Prices) (β : ℝ) : Prop :=
  (10:ℝ)*(2*(7*ε))/(2*2000000000000000000000*tiny 125)^2 +
    Compass.totalRate 50000 32 ε s x y p β/(2158400*tiny 125)^2 < 1

theorem raw {d : ℕ} [NeZero d] {B : Base d} {D : CMatrix d} {ε s x y β : ℝ} {p : Prices}
    (u : Accel.Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p) (b : Basic B D β)
    (hd : IsSelfAdjoint D) (ha : hsNorm D = 1) (ok : Fits ε s x y p β) : False := by
  obtain ⟨P,hp0,hp,hz⟩ := Compass.start (k:=32) (j:=2158400) (e:=2000000000000000000000)
    (q:=2159455) (l:=32) (r:=125) u v w f b hd ha (by decide)
    ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by push_cast;exact ok⟩
  have h0 := Prism.lift hp0
  obtain ⟨_,h1⟩ := Prism.shade h0 (m:=2) (j:=29) (z:=11887728618619)
    (f:=22762969240621565660) (w:=2175946) (b:=20971605750904684384) (g:=1710319931520214657712794) rfl
    [582109365339881747,
     434808880430597,
     11887728618619] (by decide)
  obtain ⟨_,h2⟩ := Prism.shade h1 (m:=3) (j:=26) (z:=3898057515890)
    (f:=167720003285356004) (w:=2196339) (b:=235644407291290476) (g:=423288722346050501633) rfl
    [6499233029050941,
     46120009993350,
     3898057515890] (by decide)
  obtain ⟨_,h3⟩ := Prism.shade h2 (m:=5) (j:=22) (z:=616499994923)
    (f:=4461608814133619) (w:=2226890) (b:=20758507251937896) (g:=3128365070914238304) rfl
    [560487311214040,
     13610615477384,
     2144623689962,
     616499994923] (by decide)
  obtain ⟨_,h4⟩ := Prism.shade h3 (m:=10) (j:=18) (z:=392594034725)
    (f:=418276520814833) (w:=2286547) (b:=2497590179195224) (g:=84200931401294982) rfl
    [65088623579451,
     3305519605544,
     761662521539,
     392594034725] (by decide)
  obtain ⟨_,h5⟩ := Prism.shade h4 (m:=18) (j:=14) (z:=240519416835)
    (f:=77799457735723) (w:=2398872) (b:=822837819136312) (g:=8198189689633595) rfl
    [20195068427666,
     1870970884898,
     591383124778,
     240519416835] (by decide)
  obtain ⟨_,h6⟩ := Prism.shade h5 (m:=25) (j:=10) (z:=180585512355)
    (f:=25668574056084) (w:=2566924) (b:=268682936962548) (g:=1586884057804775) rfl
    [6308520248058,
     759423762854,
     276060387381,
     180585512355] (by decide)
  obtain ⟨_,h7⟩ := Prism.shade h6 (m:=25) (j:=5) (z:=89827796563)
    (f:=10876384308681) (w:=2746749) (b:=175221263171860) (g:=572773555394418) rfl
    [3749189729865,
     608841089376,
     259985590891,
     121465127753,
     89827796563] (by decide)
  obtain ⟨Q,hQ,hn,he,ht⟩ := Ray.terminal h7 (z:=87006203033) (g:=250588929210210) (b:=87441234048165) (f:=10338238290038) rfl
    [1785264750226,
     307760500099,
     135719781078,
     97651772768,
     87006203033] (by decide)
  obtain ⟨_,_,_,hI⟩ := Ray.finish (m:=80) (by decide) hp hz (by norm_num [tiny]) hQ hn he ht
  exact Flint.impossible hI.1 hI.2

end MIPStar.Connes.Phase3Obstruction.Beacon
