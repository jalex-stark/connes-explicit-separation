import Connes.Phase3Wing.VeinSettle

/-! Read the ten partial parity relations and discharge every extra
conditional request. All index-side incidences reduce directly. -/
namespace MIPStar.Connes.Phase3Wing.Vein
open Square Prism Matrix AltPort Trit Clip Cross BlockWing.Span
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits 61 k}
  {X : Fin 98 → Obs d} {g : Registers T Q (84000*δ)}
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

theorem finish (ev : Actual scheme T X Q δ) (n : 0 ≤ δ)
    (g : Registers T Q (84000*δ)) : ∀ i, Ready g (extra i) := by
  have f := frames ev n
  have k4 := Vein.phases ev n g 5 10 11 1 false false 46 12
    rfl (by decide) (by decide) rfl rfl (by decide)
    (f.direct (1,5) (by decide)) (f.direct (1,10) (by decide)) (by norm_num) (by decide) (by decide)
  have k7 := Vein.phases ev n g 3 14 15 2 false false 36 31
    rfl (by decide) (by decide) rfl rfl (by decide)
    (f.direct (2,3) (by decide)) f.q14 (by norm_num) (by decide) (by decide)
  have k10 := Vein.phases ev n g 19 4 20 2 false false 58 60
    rfl (by decide) (by decide) rfl rfl (by decide)
    (f.direct (2,19) (by decide)) (f.direct (2,4) (by decide)) (by norm_num) (by decide) (by decide)
  have k11 := Vein.phases ev n g 21 5 22 1 true true 63 64
    rfl (by decide) (by decide) rfl rfl (by decide)
    (f.direct (1,21) (by decide)) (f.direct (1,5) (by decide)) (by norm_num) (by decide) (by decide)
  have k16 := Vein.phases ev n g 30 3 29 1 true true 77 15
    rfl (by decide) (by decide) rfl rfl (by decide)
    f.turn (f.direct (1,3) (by decide)) (by norm_num) (by decide) (by decide)
  have k22 := Vein.phases ev n g 38 37 5 2 false false 90 24
    rfl (by decide) (by decide) rfl rfl (by decide)
    (f.direct (2,38) (by decide)) (f.direct (2,37) (by decide)) (by norm_num) (by decide) (by decide)
  have k23 := Vein.phases ev n g 40 16 39 0 true true 93 3
    rfl (by decide) (by decide) rfl rfl (by decide)
    f.left f.q16 (by norm_num) (by decide) (by decide)
  have k36 := Vein.phases ev n g 30 10 49 1 false false 76 23
    rfl (by decide) (by decide) rfl rfl (by decide)
    f.turn (f.direct (1,10) (by decide)) (by norm_num) (by decide) (by decide)
  have k45 := Vein.phases ev n g 37 18 55 1 true true 89 19
    rfl (by decide) (by decide) rfl rfl (by decide)
    (f.direct (1,37) (by decide)) (f.direct (1,18) (by decide)) (by norm_num) (by decide) (by decide)
  have endcap := Vein.phases ev n g 23 0 60 32 false false 68 80
    rfl (by decide) (by decide) rfl rfl (by decide)
    f.last f.q32.switch (by norm_num) (by decide) (by decide)
  intro i
  fin_cases i
  · exact Vein.triple ev n 46 false false k4.2 rfl (by decide) (by decide)
  · exact Vein.triple ev n 46 true true k4.2 rfl (by decide) (by decide)
  · exact Vein.triple ev n 36 true false k7.1 rfl (by decide) (by decide)
  · exact Vein.triple ev n 58 true false k10.1 rfl (by decide) (by decide)
  · exact Vein.triple ev n 63 false false k11.1 rfl (by decide) (by decide)
  · exact Vein.triple ev n 77 false false k16.2 rfl (by decide) (by decide)
  · exact Vein.triple ev n 77 true true k16.2 rfl (by decide) (by decide)
  · exact Vein.triple ev n 90 false false k22.2 rfl (by decide) (by decide)
  · exact Vein.triple ev n 90 true false k22.2 rfl (by decide) (by decide)
  · exact Vein.triple ev n 93 false false k23.1 rfl (by decide) (by decide)
  · exact Vein.triple ev n 76 false false k36.2 rfl (by decide) (by decide)
  · exact Vein.triple ev n 76 true true k36.2 rfl (by decide) (by decide)
  · exact Vein.triple ev n 89 false false k45.1 rfl (by decide) (by decide)
  · exact Vein.triple ev n 68 false false endcap.2 rfl (by decide) (by decide)
  · exact Vein.triple ev n 68 true false endcap.2 rfl (by decide) (by decide)
  · exact Vein.solo g (28,0)

#print axioms finish
end
end MIPStar.Connes.Phase3Wing.Vein
