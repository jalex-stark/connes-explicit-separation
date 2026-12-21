import Connes.Phase3Wing.CleanFinish
import Deprecated.Connes.Phase3Wing.Transfer
import Deprecated.Connes.Phase3Wing.CleanTriple

/-! Declarations formerly in `Connes.Phase3Wing.CleanFinish` that no main theorem uses. -/

/-! Convert the transferred angles to the exact list of appended
requests. The last request is an unused singleton. -/
namespace MIPStar.Connes.Phase3Wing.Refine
open Square Prism Matrix AltPort Trit Clip Cross BlockWing.Span
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits 61 k}
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

theorem finish (g : Registers T Q δ) (h : Verified g scheme) (f : Full g) :
    ∀ i, Ready g (extra i) := by
  have a5t1 := f.main (1,5) (by decide)
  have a10t1 := f.main (1,10) (by decide)
  have a3t2 := f.main (2,3) (by decide)
  have a14t2 := f.main (2,14) (by decide)
  have a19t2 := f.main (2,19) (by decide)
  have a4t2 := f.main (2,4) (by decide)
  have a21t1 := f.main (1,21) (by decide)
  have a3t1 := f.main (1,3) (by decide)
  have a38t2 := f.main (2,38) (by decide)
  have a37t2 := f.main (2,37) (by decide)
  have a16t0 := f.main (0,16) (by decide)
  have a37t1 := f.main (1,37) (by decide)
  have a18t1 := f.main (1,18) (by decide)
  have a32t0 := f.main (0,32) (by decide)
  have a40t0 := f.left
  have a30t1 := f.turn
  have k4 := settle
    (h.tested (5,0) (10,0) (11,0) 46 rfl (by decide) (by decide))
    (anti_flip 0 0 a5t1) (anti_flip 0 0 a10t1)
    (h.paired (1,0) (11,0) 12 rfl)
    (h.paired (5,0) (10,0) 46 rfl)
  have k7 := settle
    (h.tested (3,0) (14,0) (15,0) 36 rfl (by decide) (by decide))
    (anti_flip 0 0 a3t2) (anti_flip 0 0 a14t2)
    (h.paired (2,0) (15,0) 31 rfl)
    (h.paired (3,0) (14,0) 36 rfl)
  have k10 := settle
    (h.tested (19,0) (4,0) (20,0) 58 rfl (by decide) (by decide))
    (anti_flip 0 0 a19t2) (anti_flip 0 0 a4t2)
    (h.paired (2,0) (20,0) 60 rfl)
    (h.paired (19,0) (4,0) 58 rfl)
  have k11 := settle
    (h.tested (21,1) (5,1) (22,0) 63 rfl (by decide) (by decide))
    (anti_flip 0 1 a21t1) (anti_flip 0 1 a5t1)
    (h.paired (1,0) (22,0) 64 rfl)
    (h.paired (21,1) (5,1) 63 rfl)
  have k16 := settle
    (h.tested (30,1) (3,1) (29,0) 77 rfl (by decide) (by decide))
    (anti_flip 0 1 a30t1) (anti_flip 0 1 a3t1)
    (h.paired (1,0) (29,0) 15 rfl)
    (h.paired (30,1) (3,1) 77 rfl)
  have k22 := settle
    (h.tested (38,0) (37,0) (5,0) 90 rfl (by decide) (by decide))
    (anti_flip 0 0 a38t2) (anti_flip 0 0 a37t2)
    (h.paired (2,0) (5,0) 24 rfl)
    (h.paired (38,0) (37,0) 90 rfl)
  have k23 := settle
    (h.tested (40,1) (16,1) (39,0) 93 rfl (by decide) (by decide))
    (anti_flip 0 1 a40t0) (anti_flip 0 1 a16t0)
    (h.paired (0,0) (39,0) 3 rfl)
    (h.paired (40,1) (16,1) 93 rfl)
  have k36 := settle
    (h.tested (30,0) (10,0) (49,0) 76 rfl (by decide) (by decide))
    (anti_flip 0 0 a30t1) (anti_flip 0 0 a10t1)
    (h.paired (1,0) (49,0) 23 rfl)
    (h.paired (30,0) (10,0) 76 rfl)
  have k45 := settle
    (h.tested (37,1) (18,1) (55,0) 89 rfl (by decide) (by decide))
    (anti_flip 0 1 a37t1) (anti_flip 0 1 a18t1)
    (h.paired (1,0) (55,0) 19 rfl)
    (h.paired (37,1) (18,1) 89 rfl)
  have endcap := settle
    (h.tested (23,0) (0,0) (60,0) 68 rfl (by decide) (by decide))
    f.last (Twine.switch a32t0)
    (h.paired (32,0) (60,0) 80 rfl)
    (h.paired (23,0) (0,0) 68 rfl)
  intro i
  fin_cases i
  · exact Refine.triple h (a := 10) (b := 5) (c := 11) 46
      rfl false false (unsign false false k4.2)
  · exact Refine.triple h (a := 10) (b := 5) (c := 11) 46
      rfl true true (unsign false false k4.2)
  · exact Refine.triple h (a := 3) (b := 14) (c := 15) 36
      rfl true false (unsign false false k7.1)
  · exact Refine.triple h (a := 19) (b := 4) (c := 20) 58
      rfl true false (unsign false false k10.1)
  · exact Refine.triple h (a := 21) (b := 5) (c := 22) 63
      rfl false false (unsign true true k11.1)
  · exact Refine.triple h (a := 3) (b := 30) (c := 29) 77
      rfl false false (unsign true true k16.2)
  · exact Refine.triple h (a := 3) (b := 30) (c := 29) 77
      rfl true true (unsign true true k16.2)
  · exact Refine.triple h (a := 37) (b := 38) (c := 5) 90
      rfl false false (unsign false false k22.2)
  · exact Refine.triple h (a := 37) (b := 38) (c := 5) 90
      rfl true false (unsign false false k22.2)
  · exact Refine.triple h (a := 40) (b := 16) (c := 39) 93
      rfl false false (unsign true true k23.1)
  · exact Refine.triple h (a := 10) (b := 30) (c := 49) 76
      rfl false false (unsign false false k36.2)
  · exact Refine.triple h (a := 10) (b := 30) (c := 49) 76
      rfl true true (unsign false false k36.2)
  · exact Refine.triple h (a := 37) (b := 18) (c := 55) 89
      rfl false false (unsign true true k45.1)
  · exact Refine.triple h (a := 0) (b := 23) (c := 60) 68
      rfl false false endcap.2
  · exact Refine.triple h (a := 0) (b := 23) (c := 60) 68
      rfl true false endcap.2
  · exact solo g (28,0)

#print axioms finish
end
end MIPStar.Connes.Phase3Wing.Refine
