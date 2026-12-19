import Connes.Phase3Wing.VeinEvidence
import Connes.Phase3Wing.Slender
import Connes.Phase3Wing.IrisPrimer
import Connes.Taper.Combine
import Connes.Twine.Rate

/-! Sector estimates for the comparisons with a common activation level. -/
namespace MIPStar.Connes.Phase3Wing.Iris
open Square Prism Matrix AltPort Trit Clip Cross Balance Taper Vein
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits 60 k}
set_option maxRecDepth 65536
set_option maxHeartbeats 4300000

open Foil
def price (z : Fin 60 × Fin 60) : ℝ :=
  if z = (1,3) ∨ z = (1,10) then 1220000 else 6810000

def anchors : List (Fin 60 × Fin 60) :=
  [(1, 5), (1, 10), (2, 3), (2, 19), (2, 4), (1, 21), (1, 3), (2, 38), (2, 37), (1, 37), (1, 18)]

theorem anchors_bounds (g : Registers T Q δ) (h : Evidence g (cut scheme find 0)) :
    ∀ z ∈ anchors, Slide T (price z*δ) (g.u (z.1,0)) (g.u (z.2,0)) true := by
  have hm0 := h.row (0,0) (1,0) (2,0) 0 1
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have hm1 := h.row (3,0) (4,0) (5,0) 34 35
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have hm2 := h.row (6,0) (7,0) (8,0) 48 49
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have cv0 := h.row (0,0) (3,0) (6,0) 2 3
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have cv1 := h.row (1,0) (4,0) (7,0) 10 11
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have cv2 := h.row (2,0) (5,0) (8,1) 24 25
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  let addr : J → Fin 60 := ![0,1,2]
  let F : Scene g := ⟨addr,Row.law addr hm0,h.near (0,0) (1,0) 0 rfl⟩
  have q3 := Balance.magic_anti hm0 hm1 hm2 cv0 cv1 cv2
  have q4 := Balance.magic_anti hm0.symm hm1.symm hm2.symm cv1 cv0 cv2
  have q5 := Balance.extend_anti hm1 (h.paired (0,0) (3,0) 2 rfl) q4
  have hs : 25376*δ ≤ 35936*δ := by linarith only [g.nonneg]
  have f3 := h.keeps F (3,0) 0 2 rfl
  have f4 := h.keeps F (4,0) 1 10 rfl
  have f5 := h.keeps F (5,0) 2 24 rfl
  have f10 := h.keeps F (10,0) 0 7 rfl
  have f13 := h.keeps F (13,0) 2 32 rfl
  have f17 := h.keeps F (17,0) 1 18 rfl
  have f18 := h.keeps F (18,0) 2 33 rfl
  have f19 := h.keeps F (19,0) 0 6 rfl
  have f21 := h.keeps F (21,0) 0 6 rfl
  have f33 := h.keeps F (33,0) 0 8 rfl
  have f34 := h.keeps F (34,0) 0 9 rfl
  have f35 := h.keeps F (35,0) 1 84 rfl
  have f37 := h.keeps F (37,0) 0 88 rfl
  have f38 := h.keeps F (38,0) 1 22 rfl
  have f45 := h.keeps F (45,0) 0 7 rfl
  have f51 := h.keeps F (51,0) 1 18 rfl
  have f53 := h.keeps F (53,0) 1 19 rfl
  have f54 := h.keeps F (54,0) 2 32 rfl
  have x4 := Twine.switch (Balance.extend_anti hm0.symm
    (h.paired (4,0) (1,0) 10 rfl) (Twine.switch q4))
  have x5 := Balance.extend_anti hm1.symm
    (h.paired (1,0) (4,0) 10 rfl) q3
  have cap10 := Foil.cap_of_test
    (h.tested (19,0) (4,0) (20,0) 58 rfl (by decide) (by decide))
    (h.paired (19,0) (4,0) 58 rfl)
    (h.paired (19,0) (20,0) 58 rfl)
    (h.paired (2,0) (20,0) 60 rfl) (anti_flip 0 0 x4)
  have cap11 := Foil.cap_of_test
    (h.tested (21,1) (5,1) (22,0) 63 rfl (by decide) (by decide))
    (h.paired (21,1) (5,1) 63 rfl)
    (h.paired (21,1) (22,0) 63 rfl)
    (h.paired (1,0) (22,0) 64 rfl) (anti_flip 0 1 x5)
  rw [show g.u (21,1) = -(g.u (21,0)) from g.flipped (21,0)] at cap11
  have rr9 := h.row (3,0) (17,0) (18,0) 38 39
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law9 := Row.law ![3,17,18] rr9
  have rr20 := h.row (35,0) (34,0) (5,0) 82 83
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law20 := Row.law ![35,34,5] rr20
  have d3x0 : Micro.Paid F (3,0) 0 0 64864 :=
    Micro.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 0
  have d3x1 : Micro.Paid F (3,0) 0 1 64864 :=
    Micro.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 1
  have d3x2 : Micro.Paid F (3,0) 0 2 64864 :=
    Micro.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 2
  have d3x3 : Micro.Paid F (3,0) 0 3 64864 :=
    Micro.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 3
  have d4x0 : Micro.Paid F (4,0) 1 0 64864 :=
    Micro.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 0
  have d4x1 : Micro.Paid F (4,0) 1 1 64864 :=
    Micro.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 1
  have d4x2 : Micro.Paid F (4,0) 1 2 64864 :=
    Micro.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 2
  have d4x3 : Micro.Paid F (4,0) 1 3 64864 :=
    Micro.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 3
  have d5x0 : Micro.Paid F (5,0) 2 0 64864 :=
    Micro.begin_at (j := 0) f5 q5 (by decide) 0
  have d5x1 : Micro.Paid F (5,0) 2 1 64864 :=
    Micro.begin_at (j := 0) f5 q5 (by decide) 1
  have d5x2 : Micro.Paid F (5,0) 2 2 64864 :=
    Micro.begin_at (j := 0) f5 q5 (by decide) 2
  have d5x3 : Micro.Paid F (5,0) 2 3 64864 :=
    Micro.begin_at (j := 0) f5 q5 (by decide) 3
  have d35x3 : Micro.Paid F (35,0) 1 3 111968 :=
    Micro.full d5x3 (by decide) f35 f34
      (law20 1 2 0 (by decide))
  have d34x3 : Micro.Paid F (34,0) 0 3 111968 :=
    Micro.full d5x3 (by decide) f34 f35
      (law20 0 2 1 (by decide))
  have d33x3 : Micro.Paid F (33,0) 0 3 132448 :=
    Micro.side d34x3
      (h.tested (0,1) (34,0) (33,0) 9 rfl (by decide) (by decide))
  have d33x1 : Micro.Paid F (33,0) 0 1 237312 :=
    Micro.gate_at d4x1
      d33x3 (by decide) f4 f33
      (h.paired (4,0) (33,0) 42 rfl) (by decide)
  have d45x1 : Micro.Paid F (45,0) 0 1 257792 :=
    Micro.side d33x1
      (h.tested (0,0) (33,0) (45,0) 8 rfl (by decide) (by decide))
  have d45x3 : Micro.Paid F (45,0) 0 3 409760 :=
    Micro.gate_at d35x3
      d45x1 (by decide) f35 f45
      (h.paired (35,0) (45,0) 85 rfl) (by decide)
  have d10x3 : Micro.Paid F (10,0) 0 3 430240 :=
    Micro.side d45x3
      (h.tested (0,1) (45,0) (10,0) 7 rfl (by decide) (by decide))
  have d10x0 : Micro.Paid F (10,0) 0 0 599968 :=
    Micro.gate_at d5x0
      d10x3 (by decide) f5 f10
      (h.paired (5,0) (10,0) 46 rfl) (by decide)
  have d35x2 : Micro.Paid F (35,0) 1 2 111968 :=
    Micro.full d5x2 (by decide) f35 f34
      (law20 1 2 0 (by decide))
  have d34x2 : Micro.Paid F (34,0) 0 2 111968 :=
    Micro.full d5x2 (by decide) f34 f35
      (law20 0 2 1 (by decide))
  have d33x2 : Micro.Paid F (33,0) 0 2 132448 :=
    Micro.side d34x2
      (h.tested (0,1) (34,0) (33,0) 9 rfl (by decide) (by decide))
  have d33x0 : Micro.Paid F (33,0) 0 0 237312 :=
    Micro.gate_at d4x0
      d33x2 (by decide) f4 f33
      (h.paired (4,0) (33,0) 42 rfl) (by decide)
  have d45x0 : Micro.Paid F (45,0) 0 0 257792 :=
    Micro.side d33x0
      (h.tested (0,0) (33,0) (45,0) 8 rfl (by decide) (by decide))
  have d45x2 : Micro.Paid F (45,0) 0 2 409760 :=
    Micro.gate_at d35x2
      d45x0 (by decide) f35 f45
      (h.paired (35,0) (45,0) 85 rfl) (by decide)
  have d10x2 : Micro.Paid F (10,0) 0 2 430240 :=
    Micro.side d45x2
      (h.tested (0,1) (45,0) (10,0) 7 rfl (by decide) (by decide))
  have d10x1 : Micro.Paid F (10,0) 0 1 599968 :=
    Micro.gate_at d5x1
      d10x2 (by decide) f5 f10
      (h.paired (5,0) (10,0) 46 rfl) (by decide)
  have d18x0 : Micro.Paid F (18,0) 2 0 111968 :=
    Micro.full d3x0 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d18x1 : Micro.Paid F (18,0) 2 1 111968 :=
    Micro.full d3x1 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d18x2 : Micro.Paid F (18,0) 2 2 111968 :=
    Micro.full d3x2 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d18x3 : Micro.Paid F (18,0) 2 3 111968 :=
    Micro.full d3x3 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d19x0 : Micro.Paid F (19,0) 0 0 205000 :=
    Foil.combined (F := F) (x := 0) (i := 0) (j := 1) (m := 2)
      (h.tested (0,0) (19,0) (21,0) 6 rfl (by decide) (by decide))
      f19 (by decide) (cap10.sign rfl) (cap11.sign rfl)
  have d19x1 : Micro.Paid F (19,0) 0 1 205000 :=
    Foil.combined (F := F) (x := 1) (i := 0) (j := 1) (m := 2)
      (h.tested (0,0) (19,0) (21,0) 6 rfl (by decide) (by decide))
      f19 (by decide) (cap10.sign rfl) (cap11.sign rfl)
  have d19x2 : Micro.Paid F (19,0) 0 2 309864 :=
    Micro.gate_at d4x2
      d19x0 (by decide) f4 f19
      (h.paired (4,0) (19,0) 58 rfl) (by decide)
  have d19x3 : Micro.Paid F (19,0) 0 3 309864 :=
    Micro.gate_at d4x3
      d19x1 (by decide) f4 f19
      (h.paired (4,0) (19,0) 58 rfl) (by decide)
  have d21x0 : Micro.Paid F (21,0) 0 0 225480 :=
    Micro.side d19x0
      (h.tested (0,0) (19,0) (21,0) 6 rfl (by decide) (by decide))
  have d21x1 : Micro.Paid F (21,0) 0 1 225480 :=
    Micro.side d19x1
      (h.tested (0,0) (19,0) (21,0) 6 rfl (by decide) (by decide))
  have d21x2 : Micro.Paid F (21,0) 0 2 395208 :=
    Micro.gate_at d5x2
      d21x1 (by decide) f5 f21
      (h.paired (5,0) (21,0) 63 rfl) (by decide)
  have d21x3 : Micro.Paid F (21,0) 0 3 395208 :=
    Micro.gate_at d5x3
      d21x0 (by decide) f5 f21
      (h.paired (5,0) (21,0) 63 rfl) (by decide)
  have d54x1 : Micro.Paid F (54,0) 2 1 132448 :=
    Micro.side d18x1
      (h.tested (2,1) (18,0) (54,0) 33 rfl (by decide) (by decide))
  have d54x0 : Micro.Paid F (54,0) 2 0 397928 :=
    Micro.gate_at d21x0
      d54x1 (by decide) f21 f54
      (h.paired (21,0) (54,0) 62 rfl) (by decide)
  have d13x0 : Micro.Paid F (13,0) 2 0 418408 :=
    Micro.side d54x0
      (h.tested (2,0) (54,0) (13,0) 32 rfl (by decide) (by decide))
  have d17x2 : Micro.Paid F (17,0) 1 2 111968 :=
    Micro.full d3x2 (by decide) f17 f18
      (law9 2 0 1 (by decide))
  have d51x2 : Micro.Paid F (51,0) 1 2 132448 :=
    Micro.side d17x2
      (h.tested (1,0) (17,0) (51,0) 18 rfl (by decide) (by decide))
  have d51x3 : Micro.Paid F (51,0) 1 3 482312 :=
    Micro.gate_at d19x3
      d51x2 (by decide) f19 f51
      (h.paired (19,0) (51,0) 59 rfl) (by decide)
  have d53x3 : Micro.Paid F (53,0) 1 3 502792 :=
    Micro.side d51x3
      (h.tested (1,1) (51,0) (53,0) 19 rfl (by decide) (by decide))
  have d53x0 : Micro.Paid F (53,0) 1 0 1379608 :=
    Micro.gate_at d13x0
      d53x3 (by decide) f13 f53
      (h.paired (13,0) (53,0) 55 rfl) (by decide)
  have d38x0 : Micro.Paid F (38,0) 1 0 1400088 :=
    Micro.side d53x0
      (h.tested (1,0) (53,0) (38,0) 22 rfl (by decide) (by decide))
  have d37x0 : Micro.Paid F (37,0) 0 0 2921360 :=
    Micro.part_at d38x0
      d5x0 (by decide)
      f5 f37
      (h.tested (38,0) (5,0) (37,0) 90 rfl (by decide) (by decide))
      (by decide)
  have d13x2 : Micro.Paid F (13,0) 2 2 523272 :=
    Micro.gate_at d4x2
      d13x0 (by decide) f4 f13
      (h.paired (4,0) (13,0) 43 rfl) (by decide)
  have d17x0 : Micro.Paid F (17,0) 1 0 111968 :=
    Micro.full d3x0 (by decide) f17 f18
      (law9 2 0 1 (by decide))
  have d51x0 : Micro.Paid F (51,0) 1 0 132448 :=
    Micro.side d17x0
      (h.tested (1,0) (17,0) (51,0) 18 rfl (by decide) (by decide))
  have d51x1 : Micro.Paid F (51,0) 1 1 377448 :=
    Micro.gate_at d19x1
      d51x0 (by decide) f19 f51
      (h.paired (19,0) (51,0) 59 rfl) (by decide)
  have d53x1 : Micro.Paid F (53,0) 1 1 397928 :=
    Micro.side d51x1
      (h.tested (1,1) (51,0) (53,0) 19 rfl (by decide) (by decide))
  have d53x2 : Micro.Paid F (53,0) 1 2 1484472 :=
    Micro.gate_at d13x2
      d53x1 (by decide) f13 f53
      (h.paired (13,0) (53,0) 55 rfl) (by decide)
  have d38x2 : Micro.Paid F (38,0) 1 2 1504952 :=
    Micro.side d53x2
      (h.tested (1,0) (53,0) (38,0) 22 rfl (by decide) (by decide))
  have d37x2 : Micro.Paid F (37,0) 0 2 3131088 :=
    Micro.part_at d38x2
      d5x2 (by decide)
      f5 f37
      (h.tested (38,0) (5,0) (37,0) 90 rfl (by decide) (by decide))
      (by decide)
  have d37x1 : Micro.Paid F (37,0) 0 1 3395024 :=
    Micro.gate_at d18x1
      d37x2 (by decide) f18 f37
      (h.paired (18,0) (37,0) 89 rfl) (by decide)
  have d37x3 : Micro.Paid F (37,0) 0 3 3185296 :=
    Micro.gate_at d18x3
      d37x0 (by decide) f18 f37
      (h.paired (18,0) (37,0) 89 rfl) (by decide)
  have d38x1 : Micro.Paid F (38,0) 1 1 1674680 :=
    Micro.gate_at d5x1
      d38x2 (by decide) f5 f38
      (h.paired (5,0) (38,0) 90 rfl) (by decide)
  have d38x3 : Micro.Paid F (38,0) 1 3 1569816 :=
    Micro.gate_at d5x3
      d38x0 (by decide) f5 f38
      (h.paired (5,0) (38,0) 90 rfl) (by decide)
  have a5t1 := Micro.collect (i:=2) (j:=1) (by decide)
    (Micro.raise (t:=64864) d5x0 (by decide))
    (Micro.raise (t:=64864) d5x1 (by decide))
    (Micro.raise (t:=64864) d5x2 (by decide))
    (Micro.raise (t:=64864) d5x3 (by decide))
  have a10t1 := Micro.collect (i:=0) (j:=1) (by decide)
    (Micro.raise (t:=599968) d10x0 (by decide))
    (Micro.raise (t:=599968) d10x1 (by decide))
    (Micro.raise (t:=599968) d10x2 (by decide))
    (Micro.raise (t:=599968) d10x3 (by decide))
  have a3t2 := Micro.collect (i:=0) (j:=2) (by decide)
    (Micro.raise (t:=64864) d3x0 (by decide))
    (Micro.raise (t:=64864) d3x1 (by decide))
    (Micro.raise (t:=64864) d3x2 (by decide))
    (Micro.raise (t:=64864) d3x3 (by decide))
  have a19t2 := Micro.collect (i:=0) (j:=2) (by decide)
    (Micro.raise (t:=309864) d19x0 (by decide))
    (Micro.raise (t:=309864) d19x1 (by decide))
    (Micro.raise (t:=309864) d19x2 (by decide))
    (Micro.raise (t:=309864) d19x3 (by decide))
  have a4t2 := Micro.collect (i:=1) (j:=2) (by decide)
    (Micro.raise (t:=64864) d4x0 (by decide))
    (Micro.raise (t:=64864) d4x1 (by decide))
    (Micro.raise (t:=64864) d4x2 (by decide))
    (Micro.raise (t:=64864) d4x3 (by decide))
  have a21t1 := Micro.collect (i:=0) (j:=1) (by decide)
    (Micro.raise (t:=395208) d21x0 (by decide))
    (Micro.raise (t:=395208) d21x1 (by decide))
    (Micro.raise (t:=395208) d21x2 (by decide))
    (Micro.raise (t:=395208) d21x3 (by decide))
  have a3t1 := Micro.collect (i:=0) (j:=1) (by decide)
    (Micro.raise (t:=64864) d3x0 (by decide))
    (Micro.raise (t:=64864) d3x1 (by decide))
    (Micro.raise (t:=64864) d3x2 (by decide))
    (Micro.raise (t:=64864) d3x3 (by decide))
  have a38t2 := Micro.collect (i:=1) (j:=2) (by decide)
    (Micro.raise (t:=1674680) d38x0 (by decide))
    (Micro.raise (t:=1674680) d38x1 (by decide))
    (Micro.raise (t:=1674680) d38x2 (by decide))
    (Micro.raise (t:=1674680) d38x3 (by decide))
  have a37t2 := Micro.collect (i:=0) (j:=2) (by decide)
    (Micro.raise (t:=3395024) d37x0 (by decide))
    (Micro.raise (t:=3395024) d37x1 (by decide))
    (Micro.raise (t:=3395024) d37x2 (by decide))
    (Micro.raise (t:=3395024) d37x3 (by decide))
  have a37t1 := Micro.collect (i:=0) (j:=1) (by decide)
    (Micro.raise (t:=3395024) d37x0 (by decide))
    (Micro.raise (t:=3395024) d37x1 (by decide))
    (Micro.raise (t:=3395024) d37x2 (by decide))
    (Micro.raise (t:=3395024) d37x3 (by decide))
  have a18t1 := Micro.collect (i:=2) (j:=1) (by decide)
    (Micro.raise (t:=111968) d18x0 (by decide))
    (Micro.raise (t:=111968) d18x1 (by decide))
    (Micro.raise (t:=111968) d18x2 (by decide))
    (Micro.raise (t:=111968) d18x3 (by decide))
  intro w u
  simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a5t1.mono (by simp (config := {decide := true}) [price]; linarith only [g.nonneg])
  · exact a10t1.mono (by simp (config := {decide := true}) [price]; linarith only [g.nonneg])
  · exact a3t2.mono (by simp (config := {decide := true}) [price]; linarith only [g.nonneg])
  · exact a19t2.mono (by simp (config := {decide := true}) [price]; linarith only [g.nonneg])
  · exact a4t2.mono (by simp (config := {decide := true}) [price]; linarith only [g.nonneg])
  · exact a21t1.mono (by simp (config := {decide := true}) [price]; linarith only [g.nonneg])
  · exact a3t1.mono (by simp (config := {decide := true}) [price]; linarith only [g.nonneg])
  · exact a38t2.mono (by simp (config := {decide := true}) [price]; linarith only [g.nonneg])
  · exact a37t2.mono (by simp (config := {decide := true}) [price]; linarith only [g.nonneg])
  · exact a37t1.mono (by simp (config := {decide := true}) [price]; linarith only [g.nonneg])
  · exact a18t1.mono (by simp (config := {decide := true}) [price]; linarith only [g.nonneg])

#print axioms anchors_bounds
end
end MIPStar.Connes.Phase3Wing.Iris
