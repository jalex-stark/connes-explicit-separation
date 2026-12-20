import Connes.Phase3Obstruction.MeridianTerminal

/-! Combine the Arc charge with the shorter travel from MeridianTrio. -/
namespace MIPStar.Connes.Phase3Obstruction.Meridian
open Lumen (finish)
open Atlas (Prices Fine)
open Ledger (Shear Motion)
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def Fits (a ε s x y : ℝ) (p : Prices) (β : ℝ) : Prop :=
  1 ≤ a ∧ (10:ℝ)*(2*(7*ε))/(2*3200000000000000000000*tiny 123)^2 +
    Arc.totalRate a 15000 46 ε s x y p β/(26186600*tiny 123)^2 < 1

theorem raw {a : ℝ} {d : ℕ} [NeZero d] {B : Base d} {D : CMatrix d} {ε s x y β : ℝ} {p : Prices}
    (u : Accel.Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p) (b : Basic B D β)
    (hd : IsSelfAdjoint D) (ha : hsNorm D = 1) (ok : Fits a ε s x y p β) : False := by
  obtain ⟨P,hp0,hp,hz⟩ := Arc.start (k:=46) (j:=26186600) (e:=3200000000000000000000)
    (q:=26199396) (l:=33) (r:=123) ok.1 u v w f b hd ha (by decide)
    ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by push_cast;exact ok.2⟩
  have h0 := Lumen.Wind.lift hp0
  obtain ⟨_,h1⟩ := Wind.shade h0 (m:=2) (j:=42) (z:=19078840450298)
    (f:=35449075592056277839) (w:=26399471) (b:=61600738020551151416) (g:=2584498407365725836815823) rfl
    [1809094668069127285,
     2589181183236799,
     97956954742440,
     19078840450298] (by decide)
  obtain ⟨_,h2⟩ := Wind.shade h1 (m:=2) (j:=38) (z:=8078483042406)
    (f:=358103941069891923) (w:=26601074) (b:=970517070310753892) (g:=622883461012728597031) rfl
    [28181351612065811,
     324389439489391,
     34817493081136,
     8078483042406] (by decide)
  obtain ⟨_,h3⟩ := Wind.shade h2 (m:=3) (j:=33) (z:=2974940517182)
    (f:=17907911361239167) (w:=26850374) (b:=71067148761281206) (g:=6323052703105878285) rfl
    [2010485242560545,
     61501502462201,
     10768337551275,
     4532186508838,
     2974940517182] (by decide)
  obtain ⟨_,h4⟩ := Wind.shade h3 (m:=5) (j:=28) (z:=1491243723630)
    (f:=2229224523312470) (w:=27223862) (b:=16679894549205862) (g:=322869128817754289) rfl
    [451694121595171,
     29290993572969,
     5279745124404,
     2255005916899,
     1491243723630] (by decide)
  obtain ⟨_,h5⟩ := Wind.shade h4 (m:=9) (j:=22) (z:=816050397724)
    (f:=444817337558011) (w:=27880677) (b:=4483512462195498) (g:=41445567065383193) rfl
    [113470698730935,
     10454555537115,
     3183455209135,
     1773217410382,
     1340804599430,
     816050397724] (by decide)
  obtain ⟨_,h6⟩ := Wind.shade h5 (m:=18) (j:=17) (z:=668724506481)
    (f:=132756245967216) (w:=29250294) (b:=1481585075735494) (g:=8585738411220558) rfl
    [36271021463004,
     4230444062958,
     1450541825947,
     858125689782,
     668724506481] (by decide)
  obtain ⟨_,h7⟩ := Wind.shade h6 (m:=25) (j:=11) (z:=319010570840)
    (f:=45427662461650) (w:=31299405) (b:=882613967183186) (g:=2813586829168511) rfl
    [20296034359123,
     3242758874429,
     918440512661,
     493125976334,
     366056380582,
     319010570840] (by decide)
  obtain ⟨_,h8⟩ := Wind.shade h7 (m:=25) (j:=5) (z:=190548941848)
    (f:=21216801783613) (w:=33492065) (b:=408349916718744) (g:=1027490730979391) rfl
    [8684261048110,
     1551909051815,
     659945424170,
     435461638572,
     248807972149,
     190548941848] (by decide)
  obtain ⟨Q,hQ,hn,he,ht⟩ := Wind.terminal h8 (z:=190979338723) (g:=487802277497770) (b:=203328276624155) (f:=21968757312262) rfl
    [4341111897873,
     802646908460,
     347249866753,
     231137878474,
     190979338723] (by decide)
  obtain ⟨_,_,_,hI⟩ := Lumen.finish (m:=77) (by decide) hp hz (by norm_num [tiny]) hQ hn he ht
  exact Sundial.impossible hI.1 hI.2

#print axioms raw
end MIPStar.Connes.Phase3Obstruction.Meridian
