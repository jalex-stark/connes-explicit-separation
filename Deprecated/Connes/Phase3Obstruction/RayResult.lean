import Connes.Phase3Obstruction.HaloPick
import Connes.Phase3Obstruction.RayFinish
import Deprecated.Connes.Phase3Obstruction.CometSix
import Deprecated.Connes.Phase3Obstruction.RaySix
import Deprecated.Connes.Phase3Obstruction.HaloTerminal
import Deprecated.Connes.Phase3Obstruction.FarePick

/-!
Concrete integer schedule at exponent 126. All certificate entries
(including the rounding conditions) are checked by the Lean kernel.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

theorem raw126 {d : ℕ} [NeZero d] {B : Base d} {D : CMatrix d}
    (u0 : Accel.Raw B D (2*(71/100*tiny 126))) (hd : IsSelfAdjoint D)
    (ha : hsNorm D = 1) : False := by
  obtain ⟨P,hp0,hp,hz⟩ := Halo.start (k:=32) (j:=2121412) (e:=999222285048100067191) (q:=2123536) (l:=32) (r:=126)
    u0 hd ha (by decide)
    (by norm_num [Halo.billAt,Halo.rate,levelFee,level,tiny])
  have h0 := Prism.lift hp0
  obtain ⟨_,h1⟩ := Prism.shade h0 (m:=2) (j:=29) (z:=10741929359536)
    (f:=15294567869744582669) (w:=2139753) (b:=14701626884637662344) (g:=854497007073515406830485) rfl
    [408017113489774655,
     360988263881299,
     10741929359536] (by decide)
  obtain ⟨_,h2⟩ := Prism.shade h1 (m:=3) (j:=26) (z:=3656232632254)
    (f:=133151031679132868) (w:=2159807) (b:=191681042295596616) (g:=284426768579222199377) rfl
    [5282919877459574,
     41233983192332,
     3656232632254] (by decide)
  obtain ⟨_,h3⟩ := Prism.shade h2 (m:=5) (j:=22) (z:=598917469140)
    (f:=3918964094772936) (w:=2189850) (b:=18372388082880640) (g:=2484523534959505137) rfl
    [495225985014426,
     12687266528335,
     2054575495479,
     598917469140] (by decide)
  obtain ⟨_,h4⟩ := Prism.shade h3 (m:=10) (j:=18) (z:=383927956025)
    (f:=387840632388954) (w:=2248515) (b:=2325960238411056) (g:=74027058678290813) rfl
    [60492697259716,
     3160291528212,
     739006101268,
     383927956025] (by decide)
  obtain ⟨_,h5⟩ := Prism.shade h4 (m:=18) (j:=14) (z:=235823907917)
    (f:=74243258025597) (w:=2358972) (b:=787350571651656) (g:=7614496243988561) rfl
    [19284082028134,
     1813232577684,
     577663966728,
     235823907917] (by decide)
  obtain ⟨_,h6⟩ := Prism.shade h5 (m:=25) (j:=10) (z:=177356684522)
    (f:=24868960222459) (w:=2524229) (b:=260657382574872) (g:=1516674237884010) rfl
    [6111205172506,
     741285674028,
     270567618768,
     177356684522] (by decide)
  obtain ⟨_,h7⟩ := Prism.shade h6 (m:=25) (j:=5) (z:=88312214906)
    (f:=10623216110642) (w:=2701063) (b:=171228605832764) (g:=555796582412156) rfl
    [3659529694845,
     596546546270,
     255258606901,
     119364803783,
     88312214906] (by decide)
  obtain ⟨Q,hQ,hn,he,ht⟩ := Ray.terminal h7 (z:=85551606573) (g:=245103543779209) (b:=85979364605865) (f:=10138514994368) rfl
    [1749634794048,
     302143179459,
     133367534600,
     96002472219,
     85551606573] (by decide)
  obtain ⟨_,_,_,hI⟩ := Ray.finish (m:=81) (by decide) hp hz (by norm_num [tiny]) hQ hn he ht
  exact Ray.impossible hI.1 hI.2

theorem no126 : ¬ Witness (tiny 126) := by
  rintro ⟨d,k,T,u,v,ht,h,g⟩
  letI := Weighted.rows_ne ht
  exact raw126 (rawPrecise T u v (tiny_pos _).le h g) (weight_self T) (weight_unit T ht)

end MIPStar.Connes.Phase3Obstruction
