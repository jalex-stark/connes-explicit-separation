import Deprecated.Connes.Phase3Obstruction.Tuned
import Deprecated.Connes.Phase3Obstruction.Heat33

/-!
Concrete integer schedule at exponent 167. All certificate entries
(including the rounding conditions) are checked by the Lean kernel.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

theorem no167 : ¬ Witness (tiny 167) := by
  rintro ⟨d,k,T,u,v,ht,h,g⟩
  letI := Weighted.rows_ne ht
  obtain ⟨P,h0,hp,hz⟩ := beginTuned (k:=25) (e:=477619705550286332891847200) (q:=5556405580) (l:=28) (r:=167)
    (Accel.raw_of_weight T u v (tiny_pos _).le h g) (weight_self T) (weight_unit T ht)
    (by norm_num [tunedCost,potUnits,shearRate,lampRate,tipRate,tiny])
  obtain ⟨_,h1⟩ := h0.advanceFast (j:=19) (z:=23088122766803896)
    (f:=85634004511924127249925) (w:=9623976773) (b:=63523421135752901102818451360) rfl
    [2750176189184446639750,
     6599327150455780101,
     323272873055904811,
     71549192049496073,
     33660839495080124,
     23088122766803896] (by decide)
  obtain ⟨_,h2⟩ := h1.advanceFast (j:=13) (z:=34648749653168241)
    (f:=1404712862766811065748) (w:=16669216742) (b:=11389837997470716923905881) rfl
    [48464399931234785060,
     1152951772019933076,
     177830244298497524,
     69840081803930490,
     43768102563774768,
     34648749653168241] (by decide)
  obtain ⟨_,h3⟩ := h2.advanceFast (j:=7) (z:=55799722784069092)
    (f:=228852532775781667546) (w:=28871930320) (b:=187719505204577587012708) rfl
    [8169092372039991985,
     622969828708473897,
     172034135005475082,
     90404761402371409,
     65536496542566202,
     55799722784069092] (by decide)
  obtain ⟨_,h4⟩ := h3.advanceFast (j:=0) (z:=87548766317874832)
    (f:=118799917669971069880) (w:=50007650227) (b:=32241277706069439666498) rfl
    [4339485157265123551,
     597557520095142821,
     221744151927673907,
     135080218329016156,
     105430182989880298,
     93143815068597018,
     87548766317874832] (by decide)
  obtain ⟨_,_,_,hI⟩ := endTuned (m:=93) (by decide) (by decide) h4 hp hz (by norm_num [tiny])
  exact denial93 hI

#print axioms no167
end MIPStar.Connes.Phase3Obstruction
