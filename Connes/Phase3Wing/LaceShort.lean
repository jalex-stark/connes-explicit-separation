import Connes.Phase3Wing.LaceGuide
import Connes.Phase3Wing.Micro

/-! Reprice the original directional proof at each step. A
separate bound for each anticommutator suffices for the omitted rows. -/
namespace MIPStar.Connes.Phase3Wing.Lace.Short
open Matrix AltPort Square Trit Clip Cross Balance Twine.Short
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits 61 k}
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

theorem finish (g : Registers T Q δ) (h : Vein.Evidence g scheme) :
    ∀ i, Ready g (extra i) := by
  have hm0 := h.row (0,0) (1,0) (2,0) 0 1
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have hm1 := h.row (3,0) (4,0) (5,0) 2 3
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have hm2 := h.row (6,0) (7,0) (8,0) 4 5
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have cv0 := h.row (0,0) (3,0) (6,0) 61 62
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have cv1 := h.row (1,0) (4,0) (7,0) 64 63
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have cv2 := h.row (2,0) (5,0) (8,1) 65 66
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  let addr : J → Fin 61 := ![0,1,2]
  let F : Scene g := ⟨addr,Row.law addr hm0,h.near (0,0) (1,0) 0 rfl⟩
  have q3 := Balance.magic_anti hm0 hm1 hm2 cv0 cv1 cv2
  have q4 := Balance.magic_anti hm0.symm hm1.symm hm2.symm cv1 cv0 cv2
  have q5 := Balance.extend_anti hm1 (h.paired (0,0) (3,0) 61 rfl) q4
  have hs : 25376*δ ≤ 35936*δ := by linarith only [g.nonneg]
  have f3 := h.keeps F (3,0) 0 61 rfl
  have f4 := h.keeps F (4,0) 1 63 rfl
  have f5 := h.keeps F (5,0) 2 65 rfl
  have f9 := h.keeps F (9,0) 1 75 rfl
  have f10 := h.keeps F (10,0) 0 70 rfl
  have f11 := h.keeps F (11,0) 1 75 rfl
  have f12 := h.keeps F (12,0) 0 71 rfl
  have f13 := h.keeps F (13,0) 2 91 rfl
  have f14 := h.keeps F (14,0) 1 78 rfl
  have f15 := h.keeps F (15,0) 2 93 rfl
  have f16 := h.keeps F (16,0) 2 90 rfl
  have f17 := h.keeps F (17,0) 1 83 rfl
  have f18 := h.keeps F (18,0) 2 89 rfl
  have f19 := h.keeps F (19,0) 0 69 rfl
  have f20 := h.keeps F (20,0) 2 98 rfl
  have f21 := h.keeps F (21,0) 0 69 rfl
  have f22 := h.keeps F (22,0) 1 95 rfl
  have f23 := h.keeps F (23,0) 0 68 rfl
  have f24 := h.keeps F (24,0) 2 88 rfl
  have f25 := h.keeps F (25,0) 0 67 rfl
  have f26 := h.keeps F (26,0) 2 97 rfl
  have f27 := h.keeps F (27,0) 0 67 rfl
  have f28 := h.keeps F (28,0) 1 77 rfl
  have f29 := h.keeps F (29,0) 1 77 rfl
  have f30 := h.keeps F (30,0) 2 87 rfl
  have f31 := h.keeps F (31,0) 1 76 rfl
  have f32 := h.keeps F (32,0) 2 86 rfl
  have f33 := h.keeps F (33,0) 0 72 rfl
  have f34 := h.keeps F (34,0) 0 73 rfl
  have f35 := h.keeps F (35,0) 1 96 rfl
  have f36 := h.keeps F (36,0) 1 84 rfl
  have f37 := h.keeps F (37,0) 0 94 rfl
  have f38 := h.keeps F (38,0) 1 85 rfl
  have f39 := h.keeps F (39,0) 0 62 rfl
  have f40 := h.keeps F (40,0) 1 81 rfl
  have f42 := h.keeps F (42,0) 2 90 rfl
  have f43 := h.keeps F (43,0) 1 75 rfl
  have f44 := h.keeps F (44,0) 1 80 rfl
  have f46 := h.keeps F (46,0) 1 79 rfl
  have f47 := h.keeps F (47,0) 0 71 rfl
  have f48 := h.keeps F (48,0) 1 74 rfl
  have f49 := h.keeps F (49,0) 1 74 rfl
  have f50 := h.keeps F (50,0) 2 87 rfl
  have f51 := h.keeps F (51,0) 1 82 rfl
  have f52 := h.keeps F (52,0) 0 61 rfl
  have f54 := h.keeps F (54,0) 2 89 rfl
  have f55 := h.keeps F (55,0) 1 82 rfl
  have f56 := h.keeps F (56,0) 2 92 rfl
  have f57 := h.keeps F (57,0) 1 63 rfl
  have f58 := h.keeps F (58,0) 1 76 rfl
  have f59 := h.keeps F (59,0) 2 86 rfl
  have rr9 := h.row (3,0) (17,0) (18,0) 8 9
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law9 := Row.law ![3,17,18] rr9
  have rr11 := h.row (21,0) (22,0) (5,0) 11 12
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law11 := Row.law ![21,22,5] rr11
  have rr12 := h.row (23,0) (4,0) (24,0) 13 14
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law12 := Row.law ![23,4,24] rr12
  have rr13 := h.row (4,0) (25,0) (26,0) 15 16
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law13 := Row.law ![4,25,26] rr13
  have rr16 := h.row (3,0) (29,0) (30,0) 17 18
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law16 := Row.law ![3,29,30] rr16
  have d5x0 : Micro.Paid F (5,0) 2 0 64864 :=
    Micro.begin_at (j := 0) f5 q5 (by decide) 0
  have d21x0 : Micro.Paid F (21,0) 0 0 111968 :=
    Micro.full d5x0 (by decide) f21 f22
      (law11 1 2 0 (by decide))
  have d19x0 : Micro.Paid F (19,0) 0 0 132448 :=
    Micro.side d21x0
      (h.tested (0,0) (21,0) (19,0) 69 rfl (by decide) (by decide))
  have d5x1 : Micro.Paid F (5,0) 2 1 64864 :=
    Micro.begin_at (j := 0) f5 q5 (by decide) 1
  have d21x1 : Micro.Paid F (21,0) 0 1 111968 :=
    Micro.full d5x1 (by decide) f21 f22
      (law11 1 2 0 (by decide))
  have d19x1 : Micro.Paid F (19,0) 0 1 132448 :=
    Micro.side d21x1
      (h.tested (0,0) (21,0) (19,0) 69 rfl (by decide) (by decide))
  have d4x2 : Micro.Paid F (4,0) 1 2 64864 :=
    Micro.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 2
  have d19x2 : Micro.Paid F (19,0) 0 2 237312 :=
    Micro.gate_at d4x2
      d19x0 (by decide) f4 f19
      (h.paired (4,0) (19,0) 10 rfl) (by decide)
  have d4x3 : Micro.Paid F (4,0) 1 3 64864 :=
    Micro.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 3
  have d19x3 : Micro.Paid F (19,0) 0 3 237312 :=
    Micro.gate_at d4x3
      d19x1 (by decide) f4 f19
      (h.paired (4,0) (19,0) 10 rfl) (by decide)
  have d4x0 : Micro.Paid F (4,0) 1 0 64864 :=
    Micro.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 0
  have d4x1 : Micro.Paid F (4,0) 1 1 64864 :=
    Micro.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 1
  have d3x0 : Micro.Paid F (3,0) 0 0 64864 :=
    Micro.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 0
  have d18x0 : Micro.Paid F (18,0) 2 0 111968 :=
    Micro.full d3x0 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d3x2 : Micro.Paid F (3,0) 0 2 64864 :=
    Micro.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 2
  have d17x2 : Micro.Paid F (17,0) 1 2 111968 :=
    Micro.full d3x2 (by decide) f17 f18
      (law9 2 0 1 (by decide))
  have d51x2 : Micro.Paid F (51,0) 1 2 132448 :=
    Micro.side d17x2
      (h.tested (1,0) (17,0) (51,0) 83 rfl (by decide) (by decide))
  have d51x3 : Micro.Paid F (51,0) 1 3 409760 :=
    Micro.gate_at d19x3
      d51x2 (by decide) f19 f51
      (h.paired (19,0) (51,0) 49 rfl) (by decide)
  have d55x3 : Micro.Paid F (55,0) 1 3 430240 :=
    Micro.side d51x3
      (h.tested (1,1) (51,0) (55,0) 82 rfl (by decide) (by decide))
  have d55x0 : Micro.Paid F (55,0) 1 0 694176 :=
    Micro.gate_at d18x0
      d55x3 (by decide) f18 f55
      (h.paired (18,0) (55,0) 23 rfl) (by decide)
  have d17x0 : Micro.Paid F (17,0) 1 0 111968 :=
    Micro.full d3x0 (by decide) f17 f18
      (law9 2 0 1 (by decide))
  have d51x0 : Micro.Paid F (51,0) 1 0 132448 :=
    Micro.side d17x0
      (h.tested (1,0) (17,0) (51,0) 83 rfl (by decide) (by decide))
  have d51x1 : Micro.Paid F (51,0) 1 1 304896 :=
    Micro.gate_at d19x1
      d51x0 (by decide) f19 f51
      (h.paired (19,0) (51,0) 49 rfl) (by decide)
  have d55x1 : Micro.Paid F (55,0) 1 1 325376 :=
    Micro.side d51x1
      (h.tested (1,1) (51,0) (55,0) 82 rfl (by decide) (by decide))
  have d18x2 : Micro.Paid F (18,0) 2 2 111968 :=
    Micro.full d3x2 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d55x2 : Micro.Paid F (55,0) 1 2 589312 :=
    Micro.gate_at d18x2
      d55x1 (by decide) f18 f55
      (h.paired (18,0) (55,0) 23 rfl) (by decide)
  have d3x3 : Micro.Paid F (3,0) 0 3 64864 :=
    Micro.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 3
  have d18x3 : Micro.Paid F (18,0) 2 3 111968 :=
    Micro.full d3x3 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d37x3 : Micro.Paid F (37,0) 0 3 1028768 :=
    Micro.part_at d55x3
      d18x3 (by decide) f18 f37
      (h.tested (55,0) (18,0) (37,0) 23 rfl (by decide) (by decide))
      (by decide)
  have d37x0 : Micro.Paid F (37,0) 0 0 1198496 :=
    Micro.gate_at d5x0
      d37x3 (by decide) f5 f37
      (h.paired (5,0) (37,0) 20 rfl) (by decide)
  have d3x1 : Micro.Paid F (3,0) 0 1 64864 :=
    Micro.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 1
  have d18x1 : Micro.Paid F (18,0) 2 1 111968 :=
    Micro.full d3x1 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d37x1 : Micro.Paid F (37,0) 0 1 819040 :=
    Micro.part_at d55x1
      d18x1 (by decide) f18 f37
      (h.tested (55,0) (18,0) (37,0) 23 rfl (by decide) (by decide))
      (by decide)
  have d5x2 : Micro.Paid F (5,0) 2 2 64864 :=
    Micro.begin_at (j := 0) f5 q5 (by decide) 2
  have d37x2 : Micro.Paid F (37,0) 0 2 988768 :=
    Micro.gate_at d5x2
      d37x1 (by decide) f5 f37
      (h.paired (5,0) (37,0) 20 rfl) (by decide)
  have d25x1 : Micro.Paid F (25,0) 0 1 111968 :=
    Micro.full d4x1 (by decide) f25 f26
      (law13 2 0 1 (by decide))
  have d27x1 : Micro.Paid F (27,0) 0 1 132448 :=
    Micro.side d25x1
      (h.tested (0,0) (25,0) (27,0) 67 rfl (by decide) (by decide))
  have d39x2 : Micro.Paid F (39,0) 0 2 85344 :=
    Micro.side d3x2
      (h.tested (0,1) (3,0) (39,0) 62 rfl (by decide) (by decide))
  have d5x3 : Micro.Paid F (5,0) 2 3 64864 :=
    Micro.begin_at (j := 0) f5 q5 (by decide) 3
  have d22x3 : Micro.Paid F (22,0) 1 3 111968 :=
    Micro.full d5x3 (by decide) f22 f21
      (law11 0 2 1 (by decide))
  have d52x1 : Micro.Paid F (52,0) 0 1 85344 :=
    Micro.side d3x1
      (h.tested (0,0) (3,0) (52,0) 61 rfl (by decide) (by decide))
  have d52x3 : Micro.Paid F (52,0) 0 3 237312 :=
    Micro.gate_at d22x3
      d52x1 (by decide) f22 f52
      (h.paired (22,0) (52,0) 51 rfl) (by decide)
  have d12x3 : Micro.Paid F (12,0) 0 3 257792 :=
    Micro.side d52x3
      (h.tested (0,1) (52,0) (12,0) 71 rfl (by decide) (by decide))
  have d27x2 : Micro.Paid F (27,0) 0 2 302176 :=
    Micro.gate_at d5x2
      d27x1 (by decide) f5 f27
      (h.paired (5,0) (27,0) 28 rfl) (by decide)
  have d30x3 : Micro.Paid F (30,0) 2 3 111968 :=
    Micro.full d3x3 (by decide) f30 f29
      (law16 1 0 2 (by decide))
  have d50x3 : Micro.Paid F (50,0) 2 3 132448 :=
    Micro.side d30x3
      (h.tested (2,0) (30,0) (50,0) 87 rfl (by decide) (by decide))
  have d50x2 : Micro.Paid F (50,0) 2 2 474624 :=
    Micro.gate_at d27x2
      d50x3 (by decide) f27 f50
      (h.paired (27,0) (50,0) 48 rfl) (by decide)
  have d56x2 : Micro.Paid F (56,0) 2 2 495104 :=
    Micro.side d50x2
      (h.tested (2,1) (50,0) (56,0) 92 rfl (by decide) (by decide))
  have d57x1 : Micro.Paid F (57,0) 1 1 85344 :=
    Micro.side d4x1
      (h.tested (1,1) (4,0) (57,0) 63 rfl (by decide) (by decide))
  have d57x2 : Micro.Paid F (57,0) 1 2 1115552 :=
    Micro.gate_at d56x2
      d57x1 (by decide) f56 f57
      (h.paired (56,0) (57,0) 57 rfl) (by decide)
  have d44x2 : Micro.Paid F (44,0) 1 2 1136032 :=
    Micro.side d57x2
      (h.tested (1,0) (57,0) (44,0) 80 rfl (by decide) (by decide))
  have d44x3 : Micro.Paid F (44,0) 1 3 1433824 :=
    Micro.gate_at d12x3
      d44x2 (by decide) f12 f44
      (h.paired (12,0) (44,0) 38 rfl) (by decide)
  have d40x3 : Micro.Paid F (40,0) 1 3 1454304 :=
    Micro.side d44x3
      (h.tested (1,1) (44,0) (40,0) 81 rfl (by decide) (by decide))
  have d40x2 : Micro.Paid F (40,0) 1 2 1579648 :=
    Micro.gate_at d39x2
      d40x3 (by decide) f39 f40
      (h.paired (39,0) (40,0) 21 rfl) (by decide)
  have d16x2 : Micro.Paid F (16,0) 2 2 1806656 :=
    Micro.part_at d39x2
      d40x2 (by decide) f40 f16
      (h.tested (39,0) (40,0) (16,0) 21 rfl (by decide) (by decide))
      (by decide)
  have d16x0 : Micro.Paid F (16,0) 2 0 1911520 :=
    Micro.gate_at d4x0
      d16x2 (by decide) f4 f16
      (h.paired (4,0) (16,0) 27 rfl) (by decide)
  have d42x0 : Micro.Paid F (42,0) 2 0 1932000 :=
    Micro.side d16x0
      (h.tested (2,0) (16,0) (42,0) 90 rfl (by decide) (by decide))
  have d42x1 : Micro.Paid F (42,0) 2 1 2104448 :=
    Micro.gate_at d27x1
      d42x0 (by decide) f27 f42
      (h.paired (27,0) (42,0) 35 rfl) (by decide)
  have d15x1 : Micro.Paid F (15,0) 2 1 2124928 :=
    Micro.side d42x1
      (h.tested (2,1) (42,0) (15,0) 93 rfl (by decide) (by decide))
  have d15x0 : Micro.Paid F (15,0) 2 0 2229792 :=
    Micro.gate_at d3x0
      d15x1 (by decide) f3 f15
      (h.paired (3,0) (15,0) 7 rfl) (by decide)
  have d39x3 : Micro.Paid F (39,0) 0 3 85344 :=
    Micro.side d3x3
      (h.tested (0,1) (3,0) (39,0) 62 rfl (by decide) (by decide))
  have d16x3 : Micro.Paid F (16,0) 2 3 1681312 :=
    Micro.part_at d39x3
      d40x3 (by decide) f40 f16
      (h.tested (39,0) (40,0) (16,0) 21 rfl (by decide) (by decide))
      (by decide)
  have d42x3 : Micro.Paid F (42,0) 2 3 1701792 :=
    Micro.side d16x3
      (h.tested (2,0) (16,0) (42,0) 90 rfl (by decide) (by decide))
  have d42x2 : Micro.Paid F (42,0) 2 2 2043968 :=
    Micro.gate_at d27x2
      d42x3 (by decide) f27 f42
      (h.paired (27,0) (42,0) 35 rfl) (by decide)
  have d15x2 : Micro.Paid F (15,0) 2 2 2064448 :=
    Micro.side d42x2
      (h.tested (2,1) (42,0) (15,0) 93 rfl (by decide) (by decide))
  have d15x3 : Micro.Paid F (15,0) 2 3 2169312 :=
    Micro.gate_at d3x3
      d15x2 (by decide) f3 f15
      (h.paired (3,0) (15,0) 7 rfl) (by decide)
  have d24x0 : Micro.Paid F (24,0) 2 0 111968 :=
    Micro.full d4x0 (by decide) f24 f23
      (law12 0 1 2 (by decide))
  have d40x0 : Micro.Paid F (40,0) 1 0 1718240 :=
    Micro.gate_at d24x0
      d40x3 (by decide) f24 f40
      (h.paired (24,0) (40,0) 47 rfl) (by decide)
  have d39x0 : Micro.Paid F (39,0) 0 0 1843584 :=
    Micro.gate_at d40x0
      d39x2 (by decide) f40 f39
      (h.paired (40,0) (39,0) 21 rfl) (by decide)
  have d24x1 : Micro.Paid F (24,0) 2 1 111968 :=
    Micro.full d4x1 (by decide) f24 f23
      (law12 0 1 2 (by decide))
  have d40x1 : Micro.Paid F (40,0) 1 1 1843584 :=
    Micro.gate_at d24x1
      d40x2 (by decide) f24 f40
      (h.paired (24,0) (40,0) 47 rfl) (by decide)
  have d39x1 : Micro.Paid F (39,0) 0 1 1968928 :=
    Micro.gate_at d40x1
      d39x3 (by decide) f40 f39
      (h.paired (40,0) (39,0) 21 rfl) (by decide)
  have d26x2 : Micro.Paid F (26,0) 2 2 111968 :=
    Micro.full d4x2 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d21x3 : Micro.Paid F (21,0) 0 3 111968 :=
    Micro.full d5x3 (by decide) f21 f22
      (law11 1 2 0 (by decide))
  have d54x2 : Micro.Paid F (54,0) 2 2 132448 :=
    Micro.side d18x2
      (h.tested (2,1) (18,0) (54,0) 89 rfl (by decide) (by decide))
  have d54x3 : Micro.Paid F (54,0) 2 3 284416 :=
    Micro.gate_at d21x3
      d54x2 (by decide) f21 f54
      (h.paired (21,0) (54,0) 53 rfl) (by decide)
  have d13x3 : Micro.Paid F (13,0) 2 3 304896 :=
    Micro.side d54x3
      (h.tested (2,0) (54,0) (13,0) 91 rfl (by decide) (by decide))
  have d13x1 : Micro.Paid F (13,0) 2 1 409760 :=
    Micro.gate_at d4x1
      d13x3 (by decide) f4 f13
      (h.paired (4,0) (13,0) 26 rfl) (by decide)
  have d58x2 : Micro.Paid F (58,0) 1 2 1136032 :=
    Micro.side d57x2
      (h.tested (1,0) (57,0) (58,0) 80 rfl (by decide) (by decide))
  have d58x1 : Micro.Paid F (58,0) 1 1 1995552 :=
    Micro.gate_at d13x1
      d58x2 (by decide) f13 f58
      (h.paired (13,0) (58,0) 58 rfl) (by decide)
  have d43x1 : Micro.Paid F (43,0) 1 1 2016032 :=
    Micro.side d58x1
      (h.tested (1,1) (58,0) (43,0) 76 rfl (by decide) (by decide))
  have d43x2 : Micro.Paid F (43,0) 1 2 2279968 :=
    Micro.gate_at d26x2
      d43x1 (by decide) f26 f43
      (h.paired (26,0) (43,0) 36 rfl) (by decide)
  have d11x2 : Micro.Paid F (11,0) 1 2 2300448 :=
    Micro.side d43x2
      (h.tested (1,0) (43,0) (11,0) 75 rfl (by decide) (by decide))
  have d10x2 : Micro.Paid F (10,0) 0 2 4722080 :=
    Micro.part_at d11x2
      d5x2 (by decide) f5 f10
      (h.tested (11,0) (5,0) (10,0) 6 rfl (by decide) (by decide))
      (by decide)
  have d9x2 : Micro.Paid F (9,0) 1 2 2300448 :=
    Micro.side d43x2
      (h.tested (1,0) (43,0) (9,0) 75 rfl (by decide) (by decide))
  have d9x3 : Micro.Paid F (9,0) 1 3 2405312 :=
    Micro.gate_at d3x3
      d9x2 (by decide) f3 f9
      (h.paired (3,0) (9,0) 24 rfl) (by decide)
  have d46x3 : Micro.Paid F (46,0) 1 3 2425792 :=
    Micro.side d9x3
      (h.tested (1,1) (9,0) (46,0) 79 rfl (by decide) (by decide))
  have d46x2 : Micro.Paid F (46,0) 1 2 7187872 :=
    Micro.gate_at d10x2
      d46x3 (by decide) f10 f46
      (h.paired (10,0) (46,0) 42 rfl) (by decide)
  have d36x2 : Micro.Paid F (36,0) 1 2 7208352 :=
    Micro.side d46x2
      (h.tested (1,0) (46,0) (36,0) 84 rfl (by decide) (by decide))
  have d36x1 : Micro.Paid F (36,0) 1 1 7378080 :=
    Micro.gate_at d5x1
      d36x2 (by decide) f5 f36
      (h.paired (5,0) (36,0) 33 rfl) (by decide)
  have d47x3 : Micro.Paid F (47,0) 0 3 257792 :=
    Micro.side d52x3
      (h.tested (0,1) (52,0) (47,0) 71 rfl (by decide) (by decide))
  have d47x1 : Micro.Paid F (47,0) 0 1 7675872 :=
    Micro.gate_at d36x1
      d47x3 (by decide) f36 f47
      (h.paired (36,0) (47,0) 43 rfl) (by decide)
  have d33x1 : Micro.Paid F (33,0) 0 1 7696352 :=
    Micro.side d47x1
      (h.tested (0,0) (47,0) (33,0) 72 rfl (by decide) (by decide))
  have d33x3 : Micro.Paid F (33,0) 0 3 7801216 :=
    Micro.gate_at d4x3
      d33x1 (by decide) f4 f33
      (h.paired (4,0) (33,0) 32 rfl) (by decide)
  have d34x3 : Micro.Paid F (34,0) 0 3 7821696 :=
    Micro.side d33x3
      (h.tested (0,1) (33,0) (34,0) 73 rfl (by decide) (by decide))
  have d34x0 : Micro.Paid F (34,0) 0 0 7991424 :=
    Micro.gate_at d5x0
      d34x3 (by decide) f5 f34
      (h.paired (5,0) (34,0) 19 rfl) (by decide)
  have d36x3 : Micro.Paid F (36,0) 1 3 7506144 :=
    Micro.gate_at d47x3
      d36x2 (by decide) f47 f36
      (h.paired (47,0) (36,0) 43 rfl) (by decide)
  have d36x0 : Micro.Paid F (36,0) 1 0 7675872 :=
    Micro.gate_at d5x0
      d36x3 (by decide) f5 f36
      (h.paired (5,0) (36,0) 33 rfl) (by decide)
  have d22x2 : Micro.Paid F (22,0) 1 2 111968 :=
    Micro.full d5x2 (by decide) f22 f21
      (law11 0 2 1 (by decide))
  have d52x0 : Micro.Paid F (52,0) 0 0 85344 :=
    Micro.side d3x0
      (h.tested (0,0) (3,0) (52,0) 61 rfl (by decide) (by decide))
  have d52x2 : Micro.Paid F (52,0) 0 2 237312 :=
    Micro.gate_at d22x2
      d52x0 (by decide) f22 f52
      (h.paired (22,0) (52,0) 51 rfl) (by decide)
  have d47x2 : Micro.Paid F (47,0) 0 2 257792 :=
    Micro.side d52x2
      (h.tested (0,1) (52,0) (47,0) 71 rfl (by decide) (by decide))
  have d47x0 : Micro.Paid F (47,0) 0 0 7973664 :=
    Micro.gate_at d36x0
      d47x2 (by decide) f36 f47
      (h.paired (36,0) (47,0) 43 rfl) (by decide)
  have d33x0 : Micro.Paid F (33,0) 0 0 7994144 :=
    Micro.side d47x0
      (h.tested (0,0) (47,0) (33,0) 72 rfl (by decide) (by decide))
  have d33x2 : Micro.Paid F (33,0) 0 2 8099008 :=
    Micro.gate_at d4x2
      d33x0 (by decide) f4 f33
      (h.paired (4,0) (33,0) 32 rfl) (by decide)
  have d34x2 : Micro.Paid F (34,0) 0 2 8119488 :=
    Micro.side d33x2
      (h.tested (0,1) (33,0) (34,0) 73 rfl (by decide) (by decide))
  have d34x1 : Micro.Paid F (34,0) 0 1 8289216 :=
    Micro.gate_at d5x1
      d34x2 (by decide) f5 f34
      (h.paired (5,0) (34,0) 19 rfl) (by decide)
  have d35x3 : Micro.Paid F (35,0) 1 3 15764576 :=
    Micro.part_at d34x3
      d5x3 (by decide) f5 f35
      (h.tested (34,0) (5,0) (35,0) 19 rfl (by decide) (by decide))
      (by decide)
  have d35x0 : Micro.Paid F (35,0) 1 0 16028512 :=
    Micro.gate_at d24x0
      d35x3 (by decide) f24 f35
      (h.paired (24,0) (35,0) 37 rfl) (by decide)
  have d35x2 : Micro.Paid F (35,0) 1 2 16360160 :=
    Micro.part_at d34x2
      d5x2 (by decide) f5 f35
      (h.tested (34,0) (5,0) (35,0) 19 rfl (by decide) (by decide))
      (by decide)
  have d35x1 : Micro.Paid F (35,0) 1 1 16624096 :=
    Micro.gate_at d24x1
      d35x2 (by decide) f24 f35
      (h.paired (24,0) (35,0) 37 rfl) (by decide)
  have d26x0 : Micro.Paid F (26,0) 2 0 111968 :=
    Micro.full d4x0 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d29x3 : Micro.Paid F (29,0) 1 3 111968 :=
    Micro.full d3x3 (by decide) f29 f30
      (law16 2 0 1 (by decide))
  have d28x3 : Micro.Paid F (28,0) 1 3 132448 :=
    Micro.side d29x3
      (h.tested (1,1) (29,0) (28,0) 77 rfl (by decide) (by decide))
  have d28x0 : Micro.Paid F (28,0) 1 0 302176 :=
    Micro.gate_at d5x0
      d28x3 (by decide) f5 f28
      (h.paired (5,0) (28,0) 29 rfl) (by decide)
  have d56x0 : Micro.Paid F (56,0) 2 0 837280 :=
    Micro.gate_at d28x0
      d56x2 (by decide) f28 f56
      (h.paired (28,0) (56,0) 56 rfl) (by decide)
  have d57x3 : Micro.Paid F (57,0) 1 3 85344 :=
    Micro.side d4x3
      (h.tested (1,1) (4,0) (57,0) 63 rfl (by decide) (by decide))
  have d57x0 : Micro.Paid F (57,0) 1 0 1799904 :=
    Micro.gate_at d56x0
      d57x3 (by decide) f56 f57
      (h.paired (56,0) (57,0) 57 rfl) (by decide)
  have d58x0 : Micro.Paid F (58,0) 1 0 1820384 :=
    Micro.side d57x0
      (h.tested (1,0) (57,0) (58,0) 80 rfl (by decide) (by decide))
  have d58x3 : Micro.Paid F (58,0) 1 3 2470176 :=
    Micro.gate_at d13x3
      d58x0 (by decide) f13 f58
      (h.paired (13,0) (58,0) 58 rfl) (by decide)
  have d43x3 : Micro.Paid F (43,0) 1 3 2490656 :=
    Micro.side d58x3
      (h.tested (1,1) (58,0) (43,0) 76 rfl (by decide) (by decide))
  have d43x0 : Micro.Paid F (43,0) 1 0 2754592 :=
    Micro.gate_at d26x0
      d43x3 (by decide) f26 f43
      (h.paired (26,0) (43,0) 36 rfl) (by decide)
  have d11x0 : Micro.Paid F (11,0) 1 0 2775072 :=
    Micro.side d43x0
      (h.tested (1,0) (43,0) (11,0) 75 rfl (by decide) (by decide))
  have d11x1 : Micro.Paid F (11,0) 1 1 2470176 :=
    Micro.gate_at d5x1
      d11x2 (by decide) f5 f11
      (h.paired (5,0) (11,0) 6 rfl) (by decide)
  have d11x3 : Micro.Paid F (11,0) 1 3 2944800 :=
    Micro.gate_at d5x3
      d11x0 (by decide) f5 f11
      (h.paired (5,0) (11,0) 6 rfl) (by decide)
  have d10x0 : Micro.Paid F (10,0) 0 0 5671328 :=
    Micro.part_at d11x0
      d5x0 (by decide) f5 f10
      (h.tested (11,0) (5,0) (10,0) 6 rfl (by decide) (by decide))
      (by decide)
  have d10x1 : Micro.Paid F (10,0) 0 1 4986016 :=
    Micro.gate_at d18x1
      d10x2 (by decide) f18 f10
      (h.paired (18,0) (10,0) 50 rfl) (by decide)
  have d10x3 : Micro.Paid F (10,0) 0 3 5935264 :=
    Micro.gate_at d18x3
      d10x0 (by decide) f18 f10
      (h.paired (18,0) (10,0) 50 rfl) (by decide)
  have d30x0 : Micro.Paid F (30,0) 2 0 111968 :=
    Micro.full d3x0 (by decide) f30 f29
      (law16 1 0 2 (by decide))
  have d48x0 : Micro.Paid F (48,0) 1 0 2775072 :=
    Micro.side d43x0
      (h.tested (1,0) (43,0) (48,0) 75 rfl (by decide) (by decide))
  have d48x3 : Micro.Paid F (48,0) 1 3 6177696 :=
    Micro.gate_at d16x3
      d48x0 (by decide) f16 f48
      (h.paired (16,0) (48,0) 45 rfl) (by decide)
  have d49x3 : Micro.Paid F (49,0) 1 3 6198176 :=
    Micro.side d48x3
      (h.tested (1,1) (48,0) (49,0) 74 rfl (by decide) (by decide))
  have d49x0 : Micro.Paid F (49,0) 1 0 6462112 :=
    Micro.gate_at d30x0
      d49x3 (by decide) f30 f49
      (h.paired (30,0) (49,0) 22 rfl) (by decide)
  have d16x1 : Micro.Paid F (16,0) 2 1 1786176 :=
    Micro.gate_at d4x1
      d16x3 (by decide) f4 f16
      (h.paired (4,0) (16,0) 27 rfl) (by decide)
  have d48x2 : Micro.Paid F (48,0) 1 2 2300448 :=
    Micro.side d43x2
      (h.tested (1,0) (43,0) (48,0) 75 rfl (by decide) (by decide))
  have d48x1 : Micro.Paid F (48,0) 1 1 5912800 :=
    Micro.gate_at d16x1
      d48x2 (by decide) f16 f48
      (h.paired (16,0) (48,0) 45 rfl) (by decide)
  have d49x1 : Micro.Paid F (49,0) 1 1 5933280 :=
    Micro.side d48x1
      (h.tested (1,1) (48,0) (49,0) 74 rfl (by decide) (by decide))
  have d30x2 : Micro.Paid F (30,0) 2 2 111968 :=
    Micro.full d3x2 (by decide) f30 f29
      (law16 1 0 2 (by decide))
  have d49x2 : Micro.Paid F (49,0) 1 2 6197216 :=
    Micro.gate_at d30x2
      d49x1 (by decide) f30 f49
      (h.paired (30,0) (49,0) 22 rfl) (by decide)
  have d23x0 : Micro.Paid F (23,0) 0 0 111968 :=
    Micro.full d4x0 (by decide) f23 f24
      (law12 2 1 0 (by decide))
  have d23x1 : Micro.Paid F (23,0) 0 1 111968 :=
    Micro.full d4x1 (by decide) f23 f24
      (law12 2 1 0 (by decide))
  have d23x2 : Micro.Paid F (23,0) 0 2 111968 :=
    Micro.full d4x2 (by decide) f23 f24
      (law12 2 1 0 (by decide))
  have d23x3 : Micro.Paid F (23,0) 0 3 111968 :=
    Micro.full d4x3 (by decide) f23 f24
      (law12 2 1 0 (by decide))
  have d31x3 : Micro.Paid F (31,0) 1 3 2490656 :=
    Micro.side d58x3
      (h.tested (1,1) (58,0) (31,0) 76 rfl (by decide) (by decide))
  have d31x0 : Micro.Paid F (31,0) 1 0 2660384 :=
    Micro.gate_at d5x0
      d31x3 (by decide) f5 f31
      (h.paired (5,0) (31,0) 30 rfl) (by decide)
  have d24x2 : Micro.Paid F (24,0) 2 2 111968 :=
    Micro.full d4x2 (by decide) f24 f23
      (law12 0 1 2 (by decide))
  have d59x2 : Micro.Paid F (59,0) 2 2 132448 :=
    Micro.side d24x2
      (h.tested (2,1) (24,0) (59,0) 88 rfl (by decide) (by decide))
  have d59x0 : Micro.Paid F (59,0) 2 0 2832832 :=
    Micro.gate_at d31x0
      d59x2 (by decide) f31 f59
      (h.paired (31,0) (59,0) 59 rfl) (by decide)
  have d32x0 : Micro.Paid F (32,0) 2 0 2853312 :=
    Micro.side d59x0
      (h.tested (2,0) (59,0) (32,0) 86 rfl (by decide) (by decide))
  have d59x1 : Micro.Paid F (59,0) 2 1 132448 :=
    Micro.side d24x1
      (h.tested (2,1) (24,0) (59,0) 88 rfl (by decide) (by decide))
  have d59x3 : Micro.Paid F (59,0) 2 3 2663104 :=
    Micro.gate_at d31x3
      d59x1 (by decide) f31 f59
      (h.paired (31,0) (59,0) 59 rfl) (by decide)
  have d32x3 : Micro.Paid F (32,0) 2 3 2683584 :=
    Micro.side d59x3
      (h.tested (2,0) (59,0) (32,0) 86 rfl (by decide) (by decide))
  have d32x1 : Micro.Paid F (32,0) 2 1 2788448 :=
    Micro.gate_at d4x1
      d32x3 (by decide) f4 f32
      (h.paired (4,0) (32,0) 31 rfl) (by decide)
  have d32x2 : Micro.Paid F (32,0) 2 2 2958176 :=
    Micro.gate_at d4x2
      d32x0 (by decide) f4 f32
      (h.paired (4,0) (32,0) 31 rfl) (by decide)
  have a11t2 : Slide T (5908032*δ) (g.u (2,0)) (g.u (11,0)) true :=
    ( Micro.collect (i:=1) (j:=2) (by decide)
    (Micro.raise (t:=2944800) d11x0 (by decide))
    (Micro.raise (t:=2944800) d11x1 (by decide))
    (Micro.raise (t:=2944800) d11x2 (by decide))
    (Micro.raise (t:=2944800) d11x3 (by decide))).mono (by push_cast; linarith only)
  have a10t2 : Slide T (11888960*δ) (g.u (2,0)) (g.u (10,0)) true :=
    ( Micro.collect (i:=0) (j:=2) (by decide)
    (Micro.raise (t:=5935264) d10x0 (by decide))
    (Micro.raise (t:=5935264) d10x1 (by decide))
    (Micro.raise (t:=5935264) d10x2 (by decide))
    (Micro.raise (t:=5935264) d10x3 (by decide))).mono (by push_cast; linarith only)
  have k4 := Lace.completed (F := F) (m := 2)
    (h.tested (11,0) (10,0) (5,0) 6 rfl (by decide) (by decide))
    a11t2 a10t2 f5 (h.paired (11,0) (10,0) 6 rfl) (by norm_num)
  have a15t1 : Slide T (4478016*δ) (g.u (1,0)) (g.u (15,0)) true :=
    ( Micro.collect (i:=2) (j:=1) (by decide)
    (Micro.raise (t:=2229792) d15x0 (by decide))
    (Micro.raise (t:=2229792) d15x1 (by decide))
    (Micro.raise (t:=2229792) d15x2 (by decide))
    (Micro.raise (t:=2229792) d15x3 (by decide))).mono (by push_cast; linarith only)
  have a3t1 : Slide T (148160*δ) (g.u (1,0)) (g.u (3,0)) true :=
    ( Micro.collect (i:=0) (j:=1) (by decide)
    (Micro.raise (t:=64864) d3x0 (by decide))
    (Micro.raise (t:=64864) d3x1 (by decide))
    (Micro.raise (t:=64864) d3x2 (by decide))
    (Micro.raise (t:=64864) d3x3 (by decide))).mono (by push_cast; linarith only)
  have k7 := Lace.completed (F := F) (m := 1)
    (h.tested (15,0) (3,0) (14,0) 7 rfl (by decide) (by decide))
    a15t1 a3t1 f14 (h.paired (15,0) (3,0) 7 rfl) (by norm_num)
  have a19t2 : Slide T (493056*δ) (g.u (2,0)) (g.u (19,0)) true :=
    ( Micro.collect (i:=0) (j:=2) (by decide)
    (Micro.raise (t:=237312) d19x0 (by decide))
    (Micro.raise (t:=237312) d19x1 (by decide))
    (Micro.raise (t:=237312) d19x2 (by decide))
    (Micro.raise (t:=237312) d19x3 (by decide))).mono (by push_cast; linarith only)
  have a4t2 : Slide T (148160*δ) (g.u (2,0)) (g.u (4,0)) true :=
    ( Micro.collect (i:=1) (j:=2) (by decide)
    (Micro.raise (t:=64864) d4x0 (by decide))
    (Micro.raise (t:=64864) d4x1 (by decide))
    (Micro.raise (t:=64864) d4x2 (by decide))
    (Micro.raise (t:=64864) d4x3 (by decide))).mono (by push_cast; linarith only)
  have k10 := Lace.completed (F := F) (m := 2)
    (h.tested (19,0) (4,0) (20,0) 10 rfl (by decide) (by decide))
    a19t2 a4t2 f20 (h.paired (19,0) (4,0) 10 rfl) (by norm_num)
  have a34t2 : Slide T (16596864*δ) (g.u (2,0)) (g.u (34,0)) true :=
    ( Micro.collect (i:=0) (j:=2) (by decide)
    (Micro.raise (t:=8289216) d34x0 (by decide))
    (Micro.raise (t:=8289216) d34x1 (by decide))
    (Micro.raise (t:=8289216) d34x2 (by decide))
    (Micro.raise (t:=8289216) d34x3 (by decide))).mono (by push_cast; linarith only)
  have a35t2 : Slide T (33266624*δ) (g.u (2,0)) (g.u (35,0)) true :=
    ( Micro.collect (i:=1) (j:=2) (by decide)
    (Micro.raise (t:=16624096) d35x0 (by decide))
    (Micro.raise (t:=16624096) d35x1 (by decide))
    (Micro.raise (t:=16624096) d35x2 (by decide))
    (Micro.raise (t:=16624096) d35x3 (by decide))).mono (by push_cast; linarith only)
  have k20 := Lace.completed (F := F) (m := 2)
    (h.tested (34,0) (35,0) (5,0) 19 rfl (by decide) (by decide))
    a34t2 a35t2 f5 (h.paired (34,0) (35,0) 19 rfl) (by norm_num)
  have a37t1 : Slide T (2415424*δ) (g.u (1,0)) (g.u (37,0)) true :=
    ( Micro.collect (i:=0) (j:=1) (by decide)
    (Micro.raise (t:=1198496) d37x0 (by decide))
    (Micro.raise (t:=1198496) d37x1 (by decide))
    (Micro.raise (t:=1198496) d37x2 (by decide))
    (Micro.raise (t:=1198496) d37x3 (by decide))).mono (by push_cast; linarith only)
  have a5t1 : Slide T (148160*δ) (g.u (1,0)) (g.u (5,0)) true :=
    ( Micro.collect (i:=2) (j:=1) (by decide)
    (Micro.raise (t:=64864) d5x0 (by decide))
    (Micro.raise (t:=64864) d5x1 (by decide))
    (Micro.raise (t:=64864) d5x2 (by decide))
    (Micro.raise (t:=64864) d5x3 (by decide))).mono (by push_cast; linarith only)
  have k22 := Lace.completed (F := F) (m := 1)
    (h.tested (37,0) (5,0) (38,0) 20 rfl (by decide) (by decide))
    a37t1 a5t1 f38 (h.paired (37,0) (5,0) 20 rfl) (by norm_num)
  have a39t2 : Slide T (3956288*δ) (g.u (2,0)) (g.u (39,0)) true :=
    ( Micro.collect (i:=0) (j:=2) (by decide)
    (Micro.raise (t:=1968928) d39x0 (by decide))
    (Micro.raise (t:=1968928) d39x1 (by decide))
    (Micro.raise (t:=1968928) d39x2 (by decide))
    (Micro.raise (t:=1968928) d39x3 (by decide))).mono (by push_cast; linarith only)
  have a40t2 : Slide T (3705600*δ) (g.u (2,0)) (g.u (40,0)) true :=
    ( Micro.collect (i:=1) (j:=2) (by decide)
    (Micro.raise (t:=1843584) d40x0 (by decide))
    (Micro.raise (t:=1843584) d40x1 (by decide))
    (Micro.raise (t:=1843584) d40x2 (by decide))
    (Micro.raise (t:=1843584) d40x3 (by decide))).mono (by push_cast; linarith only)
  have k23 := Lace.completed (F := F) (m := 2)
    (h.tested (39,0) (40,0) (16,0) 21 rfl (by decide) (by decide))
    a39t2 a40t2 f16 (h.paired (39,0) (40,0) 21 rfl) (by norm_num)
  have a49t2 : Slide T (12942656*δ) (g.u (2,0)) (g.u (49,0)) true :=
    ( Micro.collect (i:=1) (j:=2) (by decide)
    (Micro.raise (t:=6462112) d49x0 (by decide))
    (Micro.raise (t:=6462112) d49x1 (by decide))
    (Micro.raise (t:=6462112) d49x2 (by decide))
    (Micro.raise (t:=6462112) d49x3 (by decide))).mono (by push_cast; linarith only)
  have k36 := Lace.completed (F := F) (m := 2)
    (h.tested (49,0) (10,0) (30,0) 22 rfl (by decide) (by decide))
    a49t2 a10t2 f30 (h.paired (49,0) (10,0) 22 rfl) (by norm_num)
  have a55t2 : Slide T (1406784*δ) (g.u (2,0)) (g.u (55,0)) true :=
    ( Micro.collect (i:=1) (j:=2) (by decide)
    (Micro.raise (t:=694176) d55x0 (by decide))
    (Micro.raise (t:=694176) d55x1 (by decide))
    (Micro.raise (t:=694176) d55x2 (by decide))
    (Micro.raise (t:=694176) d55x3 (by decide))).mono (by push_cast; linarith only)
  have a37t2 : Slide T (2415424*δ) (g.u (2,0)) (g.u (37,0)) true :=
    ( Micro.collect (i:=0) (j:=2) (by decide)
    (Micro.raise (t:=1198496) d37x0 (by decide))
    (Micro.raise (t:=1198496) d37x1 (by decide))
    (Micro.raise (t:=1198496) d37x2 (by decide))
    (Micro.raise (t:=1198496) d37x3 (by decide))).mono (by push_cast; linarith only)
  have k45 := Lace.completed (F := F) (m := 2)
    (h.tested (55,0) (37,0) (18,0) 23 rfl (by decide) (by decide))
    a55t2 a37t2 f18 (h.paired (55,0) (37,0) 23 rfl) (by norm_num)
  have side23 : Slide T (242368*δ) (g.u (2,0)) (g.u (23,0)) true :=
    ( Micro.collect (i:=0) (j:=2) (by decide)
    (Micro.raise (t:=111968) d23x0 (by decide))
    (Micro.raise (t:=111968) d23x1 (by decide))
    (Micro.raise (t:=111968) d23x2 (by decide))
    (Micro.raise (t:=111968) d23x3 (by decide))).mono (by push_cast; linarith only)
  have side32 : Slide T (5934784*δ) (g.u (0,0)) (g.u (32,0)) true :=
    ( Micro.collect (i:=2) (j:=0) (by decide)
    (Micro.raise (t:=2958176) d32x0 (by decide))
    (Micro.raise (t:=2958176) d32x1 (by decide))
    (Micro.raise (t:=2958176) d32x2 (by decide))
    (Micro.raise (t:=2958176) d32x3 (by decide))).mono (by push_cast; linarith only)
  have endcap := Lace.endpoint
    (h.tested (23,0) (0,0) (60,0) 68 rfl (by decide) (by decide))
    (h.paired (23,0) (0,0) 68 rfl)
    (h.paired (23,0) (60,0) 68 rfl)
    (h.paired (60,0) (32,0) 60 rfl)
    (h.paired (2,0) (32,0) 86 rfl)
    side23 side32 (by norm_num)
  intro i
  fin_cases i
  · exact Lace.triple h (a := 10) (b := 11) (c := 5) 6
      rfl false false k4.2
  · exact Lace.triple h (a := 10) (b := 11) (c := 5) 6
      rfl true false k4.2
  · exact Lace.triple h (a := 3) (b := 15) (c := 14) 7
      rfl false false k7.2
  · exact Lace.triple h (a := 3) (b := 15) (c := 14) 7
      rfl true true k7.2
  · exact Lace.triple h (a := 19) (b := 4) (c := 20) 10
      rfl true false k10.1
  · exact Lace.triple h (a := 35) (b := 34) (c := 5) 19
      rfl false false k20.2
  · exact Lace.triple h (a := 35) (b := 34) (c := 5) 19
      rfl true false k20.2
  · exact Lace.triple h (a := 37) (b := 5) (c := 38) 20
      rfl true true k22.1
  · exact Lace.triple h (a := 40) (b := 39) (c := 16) 21
      rfl false false k23.2
  · exact Lace.triple h (a := 40) (b := 39) (c := 16) 21
      rfl true false k23.2
  · exact Lace.triple h (a := 10) (b := 49) (c := 30) 22
      rfl false false k36.2
  · exact Lace.triple h (a := 10) (b := 49) (c := 30) 22
      rfl true false k36.2
  · exact Lace.triple h (a := 37) (b := 55) (c := 18) 23
      rfl false false k45.2
  · exact Lace.triple h (a := 37) (b := 55) (c := 18) 23
      rfl true false k45.2
  · exact Lace.triple h (a := 0) (b := 23) (c := 60) 68
      rfl false false endcap
  · exact Lace.triple h (a := 0) (b := 23) (c := 60) 68
      rfl true false endcap

#print axioms finish
end
end MIPStar.Connes.Phase3Wing.Lace.Short
