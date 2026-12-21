import Deprecated.Connes.Phase3Obstruction.SolarBill

/-! Weighted shear and averaged transport schedule. Finish with the padded algebra obstruction of Birch. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar
open Atlas (Prices Fine)
open Ledger (Shear Motion)
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def Fits (ε s x y : ℝ) (p : Prices) (β : ℝ) : Prop :=
  (10:ℝ)*(2*(7*ε))/(2*1600000000000000000000*tiny 123)^2 +
    Invoice.totalRate 15000 42 ε s x y p β/(9344178*tiny 123)^2 < 1

theorem raw {d : ℕ} [NeZero d] {B : Base d} {D : CMatrix d} {ε s x y β : ℝ} {p : Prices}
    (u : Accel.Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p) (b : Basic B D β)
    (hd : IsSelfAdjoint D) (ha : hsNorm D = 1) (ok : Fits ε s x y p β) : False := by
  obtain ⟨P,hp0,hp,hz⟩ := Invoice.start (k:=42) (j:=9344178) (e:=1600000000000000000000)
    (q:=9348744) (l:=33) (r:=123) u v w f b hd ha (by decide)
    ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by push_cast;exact ok⟩
  have h0 := Wind.lift hp0
  obtain ⟨_,h1⟩ := Wind.shade h0 (m:=2) (j:=38) (z:=5164520118196)
    (f:=13419622694561880495) (w:=9420137) (b:=27547971063403704900) (g:=1368261330603018476682196) rfl
    [764147664238135746,
     1034339761372214,
     38056159744465,
     5164520118196] (by decide)
  obtain ⟨_,h2⟩ := Wind.shade h1 (m:=2) (j:=34) (z:=2248963330836)
    (f:=119608367626145577) (w:=9492075) (b:=266534402971301524) (g:=249608383796956397900) rfl
    [7323952405337776,
     71876284806866,
     7122645017467,
     2248963330836] (by decide)
  obtain ⟨_,h3⟩ := Wind.shade h2 (m:=3) (j:=30) (z:=1192486536373)
    (f:=6743116536756587) (w:=9581033) (b:=25954432238387772) (g:=2236572921106474010) rfl
    [694077739671562,
     22211698937618,
     3977465942147,
     1192486536373] (by decide)
  obtain ⟨_,h4⟩ := Wind.shade h3 (m:=5) (j:=26) (z:=746537216594)
    (f:=991694935948647) (w:=9714305) (b:=4517369813544488) (g:=127635726452031638) rfl
    [117076108267344,
     6481131409983,
     1527535817931,
     746537216594] (by decide)
  obtain ⟨_,h5⟩ := Wind.shade h4 (m:=9) (j:=21) (z:=297715897414)
    (f:=183739292976662) (w:=9948677) (b:=1848953287986092) (g:=19383567473124266) rfl
    [45209200931230,
     4056013279476,
     1218232324507,
     473115425734,
     297715897414] (by decide)
  obtain ⟨_,h6⟩ := Wind.shade h5 (m:=18) (j:=16) (z:=251705560197)
    (f:=53676302964352) (w:=10437398) (b:=600065504864828) (g:=3728956754875712) rfl
    [13925182341117,
     1611102066203,
     549926353929,
     324162587274,
     251705560197] (by decide)
  obtain ⟨_,h7⟩ := Wind.shade h6 (m:=25) (j:=11) (z:=132438203939)
    (f:=18932812215089) (w:=11168584) (b:=331318755795972) (g:=1177176512828588) rfl
    [7709137531972,
     868188607470,
     292348250245,
     171148886890,
     132438203939] (by decide)
  obtain ⟨_,h8⟩ := Wind.shade h7 (m:=25) (j:=5) (z:=71675733042)
    (f:=8556426817959) (w:=11950992) (b:=165412721318132) (g:=444260144291280) rfl
    [3348966773359,
     592288374723,
     250375917432,
     164457668655,
     93827726668,
     71675733042] (by decide)
  obtain ⟨Q,hQ,hn,he,ht⟩ := Wind.terminal h8 (z:=71764068890) (g:=204785694942346) (b:=81231072469894) (f:=10338198731930) rfl
    [1646788681527,
     303825472836,
     131205554376,
     87116277190,
     71764068890] (by decide)
  obtain ⟨_,_,_,hI⟩ := Ray.finish (m:=78) (by decide) hp hz (by norm_num [tiny]) hQ hn he ht
  exact Birch.impossible hI.1 hI.2

#print axioms raw
end MIPStar.Connes.Phase3Obstruction.Solar
