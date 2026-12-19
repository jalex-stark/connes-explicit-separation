import Connes.Phase3Obstruction.ZephyrTerminal

/-! Apply the new quadratic allocation to the cost profile of NorthResult. -/
namespace MIPStar.Connes.Phase3Obstruction.Zephyr
open Atlas (Prices Fine)
open Ledger (Shear Motion)
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def Fits (ε s x y : ℝ) (p : Prices) (β : ℝ) : Prop :=
  (10:ℝ)*(2*(7*ε))/(2*1600000000000000000000*tiny 125)^2 +
    North.totalRate 50000 38 ε s x y p β/(2583482*tiny 125)^2 < 1

theorem raw {d : ℕ} [NeZero d] {B : Base d} {D : CMatrix d} {ε s x y β : ℝ} {p : Prices}
    (u : Accel.Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p) (b : Basic B D β)
    (hd : IsSelfAdjoint D) (ha : hsNorm D = 1) (ok : Fits ε s x y p β) : False := by
  obtain ⟨P,hp0,hp,hz⟩ := North.start (k:=38) (j:=2583482) (e:=1600000000000000000000)
    (q:=2584745) (l:=33) (r:=125) u v w f b hd ha (by decide)
    ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by push_cast;exact ok⟩
  have h0 := Prism.lift hp0
  obtain ⟨_,h1⟩ := Zephyr.shade h0 (m:=2) (j:=35) (z:=22758018624009)
    (f:=28170333334042881729) (w:=2604484) (b:=20529402391167660444) (g:=1368257821287855120421586) rfl
    [569594755016304044,
     665650538957635,
     22758018624009] (by decide)
  obtain ⟨_,h2⟩ := Zephyr.shade h1 (m:=2) (j:=32) (z:=8574084209455)
    (f:=338343847189512093) (w:=2624374) (b:=406095228049865100) (g:=523898599904236210895) rfl
    [11186006369986219,
     93638758844256,
     8574084209455] (by decide)
  obtain ⟨_,h3⟩ := Zephyr.shade h2 (m:=3) (j:=28) (z:=1094433085291)
    (f:=10852760411070250) (w:=2648970) (b:=45224474780308964) (g:=6312573292900224783) rfl
    [1230581063569386,
     22045531065403,
     2955638400460,
     1094433085291] (by decide)
  obtain ⟨_,h4⟩ := Zephyr.shade h3 (m:=5) (j:=24) (z:=861807847970)
    (f:=1349633995481369) (w:=2685818) (b:=6004224650424384) (g:=204780736242290124) rfl
    [156571192830732,
     7902028154268,
     1783357722344,
     861807847970] (by decide)
  obtain ⟨_,h5⟩ := Zephyr.shade h4 (m:=9) (j:=19) (z:=305580171785)
    (f:=216438945535694) (w:=2750618) (b:=2181519151409040) (g:=26204585978941102) rfl
    [55596772935657,
     3353026805774,
     827910910151,
     418961399558,
     305580171785] (by decide)
  obtain ⟨_,h6⟩ := Zephyr.shade h5 (m:=18) (j:=14) (z:=201243972042)
    (f:=52023187536727) (w:=2885740) (b:=685753306730604) (g:=4381128602488565) rfl
    [15932036020030,
     1818069387157,
     620170206000,
     370358135552,
     201243972042] (by decide)
  obtain ⟨_,h7⟩ := Zephyr.shade h6 (m:=25) (j:=10) (z:=185921730114)
    (f:=21673652548945) (w:=3087899) (b:=247745652382456) (g:=1098901276342606) rfl
    [5657189974926,
     785108974446,
     295879003474,
     185921730114] (by decide)
  obtain ⟨_,h8⟩ := Zephyr.shade h7 (m:=25) (j:=5) (z:=91135121305)
    (f:=10266693814792) (w:=3304220) (b:=180308229316856) (g:=503037151157880) rfl
    [3777217627810,
     664351479158,
     282571887397,
     130712180881,
     91135121305] (by decide)
  obtain ⟨Q,hQ,hn,he,ht⟩ := Zephyr.terminal h8 (z:=84200152320) (g:=243543799282690) (b:=93969189872264) (f:=10338236028872) rfl
    [1901557017553,
     344853557759,
     148993848254,
     100358429508,
     84200152320] (by decide)
  obtain ⟨_,_,_,hI⟩ := Ray.finish (m:=80) (by decide) hp hz (by norm_num [tiny]) hQ hn he ht
  exact Flint.impossible hI.1 hI.2

#print axioms raw
end MIPStar.Connes.Phase3Obstruction.Zephyr
