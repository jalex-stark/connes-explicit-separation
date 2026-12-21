import Deprecated.Connes.Phase3Wing.Skip
import Deprecated.Connes.Phase3Wing.Plate
import Connes.BlockWing.SpanData
import Connes.Taper.Combine
import Deprecated.Connes.Twine.Pins

/-! The two last missing anticommutators follow from the initial layer,
with one directly paid shared sign. Directions follow BlockWing.Span,
selecting only the required nodes and repricing each step. -/
namespace MIPStar.Connes.Phase3Wing
open Square Prism Matrix AltPort Trit Clip Cross Taper BlockWing.Span
set_option maxRecDepth 65536
set_option maxHeartbeats 3400000

private theorem tests :
    planned scheme find 1 [(0,40),(23,32)] = true := by decide

theorem second : LocalStep scheme find 13 := by
  intro d k T Q δ X z g h v a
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
  let addr : J → Fin 61 := ![0,1,2]
  let F : Scene g := ⟨addr,Row.law addr hm0,h.near (0,0) (1,0) 0 rfl⟩
  have q3 := magic_anti hm0 hm1 hm2 cv0 cv1 cv2
  have q4 := magic_anti hm0.symm hm1.symm hm2.symm cv1 cv0 cv2
  have q5 := extend_anti hm1 (h.paired (0,0) (3,0) 2 rfl) q4
  have hs : 65536*δ ≤ 131072*δ := by linarith only [g.nonneg]
  have f3 := h.keeps F (3,0) 0 2 rfl
  have f4 := h.keeps F (4,0) 1 10 rfl
  have f5 := h.keeps F (5,0) 2 24 rfl
  have f9 := h.keeps F (9,0) 1 12 rfl
  have f10 := h.keeps F (10,0) 0 7 rfl
  have f12 := h.keeps F (12,0) 0 5 rfl
  have f13 := h.keeps F (13,0) 2 32 rfl
  have f17 := h.keeps F (17,0) 1 18 rfl
  have f18 := h.keeps F (18,0) 2 33 rfl
  have f19 := h.keeps F (19,0) 0 6 rfl
  have f21 := h.keeps F (21,0) 0 6 rfl
  have f23 := h.keeps F (23,0) 0 68 rfl
  have f24 := h.keeps F (24,0) 2 27 rfl
  have f25 := h.keeps F (25,0) 0 4 rfl
  have f26 := h.keeps F (26,0) 2 72 rfl
  have f31 := h.keeps F (31,0) 1 13 rfl
  have f32 := h.keeps F (32,0) 2 26 rfl
  have f33 := h.keeps F (33,0) 0 8 rfl
  have f34 := h.keeps F (34,0) 0 9 rfl
  have f35 := h.keeps F (35,0) 1 84 rfl
  have f36 := h.keeps F (36,0) 1 20 rfl
  have f40 := h.keeps F (40,0) 1 17 rfl
  have f43 := h.keeps F (43,0) 1 12 rfl
  have f44 := h.keeps F (44,0) 1 16 rfl
  have f45 := h.keeps F (45,0) 0 7 rfl
  have f46 := h.keeps F (46,0) 1 20 rfl
  have f47 := h.keeps F (47,0) 0 5 rfl
  have f54 := h.keeps F (54,0) 2 32 rfl
  have f58 := h.keeps F (58,0) 1 13 rfl
  have f59 := h.keeps F (59,0) 2 26 rfl
  have x4 := Twine.switch (extend_anti hm0.symm
    (h.paired (4,0) (1,0) 10 rfl) (Twine.switch q4))
  have x5 := extend_anti hm1.symm
    (h.paired (1,0) (4,0) 10 rfl) q3
  obtain ⟨S,sp⟩ := pivot (q:=(10,0)) (b:=(43,0)) (X:=X 46) (Y:=X 12)
    x5 (yes_proj (Q 11))
    ((a 46).tests (11,0) (by decide)) ((a 46).tests (10,0) (by decide))
    ((a 12).tests (11,0) (by decide)) ((a 12).tests (43,0) (by decide))
  obtain ⟨R,rp⟩ := pivot (q:=(10,0)) (b:=(9,0)) (X:=X 46) (Y:=X 12)
    x5 (yes_proj (Q 11))
    ((a 46).tests (11,0) (by decide)) ((a 46).tests (10,0) (by decide))
    ((a 12).tests (11,0) (by decide)) ((a 12).tests (9,0) (by decide))
  have cap10 := cap_of_test
    (h.tested (19,0) (4,0) (20,0) 58 rfl (by decide) (by decide))
    (h.paired (19,0) (4,0) 58 rfl)
    (h.paired (19,0) (20,0) 58 rfl)
    (h.paired (2,0) (20,0) 60 rfl) (anti_flip 0 0 x4)
  have cap11 := cap_of_test
    (h.tested (21,1) (5,1) (22,0) 63 rfl (by decide) (by decide))
    (h.paired (21,1) (5,1) 63 rfl)
    (h.paired (21,1) (22,0) 63 rfl)
    (h.paired (1,0) (22,0) 64 rfl) (anti_flip 0 1 x5)
  rw [show g.u (21,1) = -(g.u (21,0)) from g.flipped (21,0)] at cap11
  have rr9 := h.row (3,0) (17,0) (18,0) 38 39
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law9 := Row.law ![3,17,18] rr9
  have rr12 := h.row (23,0) (4,0) (24,0) 66 67
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law12 := Row.law ![23,4,24] rr12
  have rr13 := h.row (4,0) (25,0) (26,0) 40 41
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law13 := Row.law ![4,25,26] rr13
  have rr20 := h.row (35,0) (34,0) (5,0) 82 83
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law20 := Row.law ![35,34,5] rr20
  have d4x0 : Tick F (4,0) 1 0 0 :=
    Tick.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 0
  have d23x0 : Tick F (23,0) 0 0 1 :=
    Tick.full d4x0 (by decide) f23 f24
      (law12 2 1 0 (by decide))
  have d4x1 : Tick F (4,0) 1 1 0 :=
    Tick.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 1
  have d23x1 : Tick F (23,0) 0 1 1 :=
    Tick.full d4x1 (by decide) f23 f24
      (law12 2 1 0 (by decide))
  have d4x2 : Tick F (4,0) 1 2 0 :=
    Tick.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 2
  have d23x2 : Tick F (23,0) 0 2 1 :=
    Tick.full d4x2 (by decide) f23 f24
      (law12 2 1 0 (by decide))
  have d4x3 : Tick F (4,0) 1 3 0 :=
    Tick.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 3
  have d23x3 : Tick F (23,0) 0 3 1 :=
    Tick.full d4x3 (by decide) f23 f24
      (law12 2 1 0 (by decide))
  have d5x0 : Tick F (5,0) 2 0 0 :=
    Tick.begin_at (j := 0) f5 q5 (by decide) 0
  have d26x3 : Tick F (26,0) 2 3 1 :=
    Tick.full d4x3 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d5x3 : Tick F (5,0) 2 3 0 :=
    Tick.begin_at (j := 0) f5 q5 (by decide) 3
  have d35x3 : Tick F (35,0) 1 3 1 :=
    Tick.full d5x3 (by decide) f35 f34
      (law20 1 2 0 (by decide))
  have d34x3 : Tick F (34,0) 0 3 1 :=
    Tick.full d5x3 (by decide) f34 f35
      (law20 0 2 1 (by decide))
  have d33x3 : Tick F (33,0) 0 3 2 :=
    Tick.side d34x3
      (h.tested (0,1) (34,0) (33,0) 9 rfl (by decide) (by decide))
  have d33x1 : Tick F (33,0) 0 1 4 :=
    Twine.gate_at d4x1
      d33x3 (by decide) f4 f33
      (h.paired (4,0) (33,0) 42 rfl) (by decide)
  have d45x1 : Tick F (45,0) 0 1 5 :=
    Tick.side d33x1
      (h.tested (0,0) (33,0) (45,0) 8 rfl (by decide) (by decide))
  have d45x3 : Tick F (45,0) 0 3 8 :=
    Twine.gate_at d35x3
      d45x1 (by decide) f35 f45
      (h.paired (35,0) (45,0) 85 rfl) (by decide)
  have d10x3 : Tick F (10,0) 0 3 9 :=
    Tick.side d45x3
      (h.tested (0,1) (45,0) (10,0) 7 rfl (by decide) (by decide))
  have d10x0 : Tick F (10,0) 0 0 12 :=
    Twine.gate_at d5x0
      d10x3 (by decide) f5 f10
      (h.paired (5,0) (10,0) 46 rfl) (by decide)
  have d43x0 : Tick F (43,0) 1 0 239 :=
    Phase3Wing.skip d5x0 d10x0 (by decide) f10 f43 sp
  have d43x3 : Tick F (43,0) 1 3 244 :=
    Twine.gate_at d26x3
      d43x0 (by decide) f26 f43
      (h.paired (26,0) (43,0) 73 rfl) (by decide)
  have d31x3 : Tick F (31,0) 1 3 245 :=
    Tick.side d43x3
      (h.tested (1,1) (43,0) (31,0) 13 rfl (by decide) (by decide))
  have d31x0 : Tick F (31,0) 1 0 248 :=
    Twine.gate_at d5x0
      d31x3 (by decide) f5 f31
      (h.paired (5,0) (31,0) 44 rfl) (by decide)
  have d24x2 : Tick F (24,0) 2 2 1 :=
    Tick.full d4x2 (by decide) f24 f23
      (law12 0 1 2 (by decide))
  have d59x2 : Tick F (59,0) 2 2 2 :=
    Tick.side d24x2
      (h.tested (2,1) (24,0) (59,0) 27 rfl (by decide) (by decide))
  have d59x0 : Tick F (59,0) 2 0 252 :=
    Twine.gate_at d31x0
      d59x2 (by decide) f31 f59
      (h.paired (31,0) (59,0) 78 rfl) (by decide)
  have d32x0 : Tick F (32,0) 2 0 253 :=
    Tick.side d59x0
      (h.tested (2,0) (59,0) (32,0) 26 rfl (by decide) (by decide))
  have d24x1 : Tick F (24,0) 2 1 1 :=
    Tick.full d4x1 (by decide) f24 f23
      (law12 0 1 2 (by decide))
  have d59x1 : Tick F (59,0) 2 1 2 :=
    Tick.side d24x1
      (h.tested (2,1) (24,0) (59,0) 27 rfl (by decide) (by decide))
  have d59x3 : Tick F (59,0) 2 3 249 :=
    Twine.gate_at d31x3
      d59x1 (by decide) f31 f59
      (h.paired (31,0) (59,0) 78 rfl) (by decide)
  have d32x3 : Tick F (32,0) 2 3 250 :=
    Tick.side d59x3
      (h.tested (2,0) (59,0) (32,0) 26 rfl (by decide) (by decide))
  have d32x1 : Tick F (32,0) 2 1 252 :=
    Twine.gate_at d4x1
      d32x3 (by decide) f4 f32
      (h.paired (4,0) (32,0) 81 rfl) (by decide)
  have d32x2 : Tick F (32,0) 2 2 255 :=
    Twine.gate_at d4x2
      d32x0 (by decide) f4 f32
      (h.paired (4,0) (32,0) 81 rfl) (by decide)
  have d24x0 : Tick F (24,0) 2 0 1 :=
    Tick.full d4x0 (by decide) f24 f23
      (law12 0 1 2 (by decide))
  have d3x1 : Tick F (3,0) 0 1 0 :=
    Tick.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 1
  have d9x0 : Tick F (9,0) 1 0 239 :=
    Phase3Wing.skip d5x0 d10x0 (by decide) f10 f9 rp
  have d9x1 : Tick F (9,0) 1 1 241 :=
    Twine.gate_at d3x1
      d9x0 (by decide) f3 f9
      (h.paired (3,0) (9,0) 37 rfl) (by decide)
  have d46x1 : Tick F (46,0) 1 1 242 :=
    Tick.side d9x1
      (h.tested (1,1) (9,0) (46,0) 21 rfl (by decide) (by decide))
  have d46x0 : Tick F (46,0) 1 0 256 :=
    Twine.gate_at d10x0
      d46x1 (by decide) f10 f46
      (h.paired (10,0) (46,0) 51 rfl) (by decide)
  have d36x0 : Tick F (36,0) 1 0 257 :=
    Tick.side d46x0
      (h.tested (1,0) (46,0) (36,0) 20 rfl (by decide) (by decide))
  have d36x3 : Tick F (36,0) 1 3 260 :=
    Twine.gate_at d5x3
      d36x0 (by decide) f5 f36
      (h.paired (5,0) (36,0) 87 rfl) (by decide)
  have d47x1 : Tick F (47,0) 0 1 5 :=
    Tick.side d33x1
      (h.tested (0,0) (33,0) (47,0) 8 rfl (by decide) (by decide))
  have d47x3 : Tick F (47,0) 0 3 267 :=
    Twine.gate_at d36x3
      d47x1 (by decide) f36 f47
      (h.paired (36,0) (47,0) 86 rfl) (by decide)
  have d12x3 : Tick F (12,0) 0 3 268 :=
    Tick.side d47x3
      (h.tested (0,1) (47,0) (12,0) 5 rfl (by decide) (by decide))
  have d19x0 : Tick F (19,0) 0 0 23 :=
    combined (F := F) (x := 0) (i := 0) (j := 1) (m := 2)
      (h.tested (0,0) (19,0) (21,0) 6 rfl (by decide) (by decide))
      f19 (by decide) (cap10.sign rfl) (cap11.sign rfl)
  have d21x0 : Tick F (21,0) 0 0 24 :=
    Tick.side d19x0
      (h.tested (0,0) (19,0) (21,0) 6 rfl (by decide) (by decide))
  have d18x1 : Tick F (18,0) 2 1 1 :=
    Tick.full d3x1 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d54x1 : Tick F (54,0) 2 1 2 :=
    Tick.side d18x1
      (h.tested (2,1) (18,0) (54,0) 33 rfl (by decide) (by decide))
  have d54x0 : Tick F (54,0) 2 0 28 :=
    Twine.gate_at d21x0
      d54x1 (by decide) f21 f54
      (h.paired (21,0) (54,0) 62 rfl) (by decide)
  have d13x0 : Tick F (13,0) 2 0 29 :=
    Tick.side d54x0
      (h.tested (2,0) (54,0) (13,0) 32 rfl (by decide) (by decide))
  have d13x2 : Tick F (13,0) 2 2 31 :=
    Twine.gate_at d4x2
      d13x0 (by decide) f4 f13
      (h.paired (4,0) (13,0) 43 rfl) (by decide)
  have d26x1 : Tick F (26,0) 2 1 1 :=
    Tick.full d4x1 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d5x2 : Tick F (5,0) 2 2 0 :=
    Tick.begin_at (j := 0) f5 q5 (by decide) 2
  have d35x2 : Tick F (35,0) 1 2 1 :=
    Tick.full d5x2 (by decide) f35 f34
      (law20 1 2 0 (by decide))
  have d34x2 : Tick F (34,0) 0 2 1 :=
    Tick.full d5x2 (by decide) f34 f35
      (law20 0 2 1 (by decide))
  have d33x2 : Tick F (33,0) 0 2 2 :=
    Tick.side d34x2
      (h.tested (0,1) (34,0) (33,0) 9 rfl (by decide) (by decide))
  have d33x0 : Tick F (33,0) 0 0 4 :=
    Twine.gate_at d4x0
      d33x2 (by decide) f4 f33
      (h.paired (4,0) (33,0) 42 rfl) (by decide)
  have d45x0 : Tick F (45,0) 0 0 5 :=
    Tick.side d33x0
      (h.tested (0,0) (33,0) (45,0) 8 rfl (by decide) (by decide))
  have d45x2 : Tick F (45,0) 0 2 8 :=
    Twine.gate_at d35x2
      d45x0 (by decide) f35 f45
      (h.paired (35,0) (45,0) 85 rfl) (by decide)
  have d10x2 : Tick F (10,0) 0 2 9 :=
    Tick.side d45x2
      (h.tested (0,1) (45,0) (10,0) 7 rfl (by decide) (by decide))
  have d43x2 : Tick F (43,0) 1 2 236 :=
    Phase3Wing.skip d5x2 d10x2 (by decide) f10 f43 sp
  have d43x1 : Tick F (43,0) 1 1 241 :=
    Twine.gate_at d26x1
      d43x2 (by decide) f26 f43
      (h.paired (26,0) (43,0) 73 rfl) (by decide)
  have d58x1 : Tick F (58,0) 1 1 242 :=
    Tick.side d43x1
      (h.tested (1,1) (43,0) (58,0) 13 rfl (by decide) (by decide))
  have d58x2 : Tick F (58,0) 1 2 307 :=
    Twine.gate_at d13x2
      d58x1 (by decide) f13 f58
      (h.paired (13,0) (58,0) 54 rfl) (by decide)
  have d44x2 : Tick F (44,0) 1 2 308 :=
    Tick.side d58x2
      (h.tested (1,0) (58,0) (44,0) 16 rfl (by decide) (by decide))
  have d44x3 : Tick F (44,0) 1 3 578 :=
    Twine.gate_at d12x3
      d44x2 (by decide) f12 f44
      (h.paired (12,0) (44,0) 52 rfl) (by decide)
  have d40x3 : Tick F (40,0) 1 3 579 :=
    Tick.side d44x3
      (h.tested (1,1) (44,0) (40,0) 17 rfl (by decide) (by decide))
  have d40x0 : Tick F (40,0) 1 0 584 :=
    Twine.gate_at d24x0
      d40x3 (by decide) f24 f40
      (h.paired (24,0) (40,0) 70 rfl) (by decide)
  have d12x1 : Tick F (12,0) 0 1 270 :=
    Twine.gate_at d4x1
      d12x3 (by decide) f4 f12
      (h.paired (4,0) (12,0) 53 rfl) (by decide)
  have d58x3 : Tick F (58,0) 1 3 245 :=
    Tick.side d43x3
      (h.tested (1,1) (43,0) (58,0) 13 rfl (by decide) (by decide))
  have d58x0 : Tick F (58,0) 1 0 306 :=
    Twine.gate_at d13x0
      d58x3 (by decide) f13 f58
      (h.paired (13,0) (58,0) 54 rfl) (by decide)
  have d44x0 : Tick F (44,0) 1 0 307 :=
    Tick.side d58x0
      (h.tested (1,0) (58,0) (44,0) 16 rfl (by decide) (by decide))
  have d44x1 : Tick F (44,0) 1 1 579 :=
    Twine.gate_at d12x1
      d44x0 (by decide) f12 f44
      (h.paired (12,0) (44,0) 52 rfl) (by decide)
  have d40x1 : Tick F (40,0) 1 1 580 :=
    Tick.side d44x1
      (h.tested (1,1) (44,0) (40,0) 17 rfl (by decide) (by decide))
  have d40x2 : Tick F (40,0) 1 2 585 :=
    Twine.gate_at d24x2
      d40x1 (by decide) f24 f40
      (h.paired (24,0) (40,0) 70 rfl) (by decide)
  have a40t0 := Tick.anti (n := budget 13) (i := 1) (j := 0) (by decide)
    (Tick.raise (f := (budget 13)) d40x0 (by decide))
    (Tick.raise (f := (budget 13)) d40x1 (by decide))
    (Tick.raise (f := (budget 13)) d40x2 (by decide))
    (Tick.raise (f := (budget 13)) d40x3 (by decide))
  have short23 := Tick.anti (n := 255) (i := 0) (j := 2) (by decide)
    (Tick.raise (f := 255) d23x0 (by decide))
    (Tick.raise (f := 255) d23x1 (by decide))
    (Tick.raise (f := 255) d23x2 (by decide))
    (Tick.raise (f := 255) d23x3 (by decide))
  have short32 := Tick.anti (n := 255) (i := 2) (j := 0) (by decide)
    (Tick.raise (f := 255) d32x0 (by decide))
    (Tick.raise (f := 255) d32x1 (by decide))
    d32x2
    (Tick.raise (f := 255) d32x3 (by decide))
  have vs := vanish v 60 68 80 (23,0) (0,0) (32,0)
    rfl rfl rfl (by decide) short32
  have a32t23 := BlockWing.goal (t := budget 13) vs short23
    (h.paired (2,0) (32,0) 26 rfl) (by decide)
  refine confirm (g := g) (t := 13) tests ?_
  intro b u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl
  · exact a40t0
  · exact a32t23

end MIPStar.Connes.Phase3Wing
