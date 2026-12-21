import Deprecated.Connes.Phase3Wing.LaceStage1
import Deprecated.Connes.Phase3Wing.LaceDivide
import Deprecated.Connes.Phase3Wing.LaceAngle
import Connes.Phase3Wing.Slender

/-! Individual anticommutators computed on the initial layer.
The two uses of the last delayed sign are eliminated on the right. -/
namespace MIPStar.Connes.Phase3Wing.Lace.Line
open Matrix AltPort Square Trit Clip Cross Prism Balance Taper.Line
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 7500000
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits 61 k}
  {X : Fin 98 → Obs d}

structure Trace (T : Rect d k) (Q : Clip.Bits 61 k) (δ : ℝ) : Prop where
  a5t1 : Foil.Arc T Q 1 5 (40000*δ)
  a10t1 : Foil.Arc T Q 1 10 (260000*δ)
  a3t2 : Foil.Arc T Q 2 3 (40000*δ)
  a14t2 : Foil.Arc T Q 2 14 (1300000*δ)
  a19t2 : Foil.Arc T Q 2 19 (140000*δ)
  a4t2 : Foil.Arc T Q 2 4 (40000*δ)
  a21t1 : Foil.Arc T Q 1 21 (170000*δ)
  a3t1 : Foil.Arc T Q 1 3 (40000*δ)
  a37t1 : Foil.Arc T Q 1 37 (570000*δ)
  a16t0 : Foil.Arc T Q 0 16 (2270000*δ)
  a40t0 : Foil.Arc T Q 0 40 (16080000*δ)
  a49t2 : Foil.Arc T Q 2 49 (5840000*δ)
  a10t2 : Foil.Arc T Q 2 10 (260000*δ)
  a55t2 : Foil.Arc T Q 2 55 (330000*δ)
  a37t2 : Foil.Arc T Q 2 37 (570000*δ)
  last : ∀ x y, Square.Close (11000000*δ)
    (T*Clip.read Q (0,Trit.bit x)*Clip.read Q (23,Trit.bit y))
    (T*Clip.read Q (0,Trit.bit x)*Clip.read Q (60,Trit.bit (x ^^ y)))

theorem trace (g : Registers T (standin Q find 0 0) δ)
    (h : Vein.Evidence g (cut scheme find 0))
    (a : Raw T Q X scheme (12/5*δ))
    (cp : Copy T (yes (Q 39)) (136800*δ)) :
    Trace T Q (12/5*δ) := by
  have hm0 := h.row (0,0) (1,0) (2,0) 0 1
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have hm1 := h.row (3,0) (4,0) (5,0) 2 3
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have hm2 := h.row (6,0) (7,0) (8,0) 4 5
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have cv0 := h.row (0,0) (3,0) (6,0) 60 61
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have cv1 := h.row (1,0) (4,0) (7,0) 63 62
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have cv2 := h.row (2,0) (5,0) (8,1) 64 65
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  let addr : J → Fin 61 := ![0,1,2]
  let F : Scene g := ⟨addr,Row.law addr hm0,h.near (0,0) (1,0) 0 rfl⟩
  have q3 := Balance.magic_anti hm0 hm1 hm2 cv0 cv1 cv2
  have q4 := Balance.magic_anti hm0.symm hm1.symm hm2.symm cv1 cv0 cv2
  have q5 := Balance.extend_anti hm1 (h.paired (0,0) (3,0) 60 rfl) q4
  have hs : 25376*δ ≤ 35936*δ := by linarith only [g.nonneg]
  have f3 := h.keeps F (3,0) 0 60 rfl
  have f4 := h.keeps F (4,0) 1 62 rfl
  have f5 := h.keeps F (5,0) 2 64 rfl
  have f9 := h.keeps F (9,0) 1 74 rfl
  have f10 := h.keeps F (10,0) 0 69 rfl
  have f14 := h.keeps F (14,0) 1 77 rfl
  have f16 := h.keeps F (16,0) 2 89 rfl
  have f17 := h.keeps F (17,0) 1 82 rfl
  have f18 := h.keeps F (18,0) 2 88 rfl
  have f19 := h.keeps F (19,0) 0 68 rfl
  have f20 := h.keeps F (20,0) 2 97 rfl
  have f21 := h.keeps F (21,0) 0 68 rfl
  have f22 := h.keeps F (22,0) 1 94 rfl
  have f23 := h.keeps F (23,0) 0 67 rfl
  have f24 := h.keeps F (24,0) 2 87 rfl
  have f25 := h.keeps F (25,0) 0 66 rfl
  have f26 := h.keeps F (26,0) 2 96 rfl
  have f27 := h.keeps F (27,0) 0 66 rfl
  have f31 := h.keeps F (31,0) 1 75 rfl
  have f32 := h.keeps F (32,0) 2 85 rfl
  have f33 := h.keeps F (33,0) 0 71 rfl
  have f34 := h.keeps F (34,0) 0 72 rfl
  have f35 := h.keeps F (35,0) 1 95 rfl
  have f37 := h.keeps F (37,0) 0 93 rfl
  have f38 := h.keeps F (38,0) 1 84 rfl
  have f40 := h.keeps F (40,0) 1 80 rfl
  have f41 := h.keeps F (41,0) 1 77 rfl
  have f42 := h.keeps F (42,0) 2 89 rfl
  have f43 := h.keeps F (43,0) 1 74 rfl
  have f45 := h.keeps F (45,0) 0 69 rfl
  have f48 := h.keeps F (48,0) 1 73 rfl
  have f49 := h.keeps F (49,0) 1 73 rfl
  have f51 := h.keeps F (51,0) 1 81 rfl
  have f55 := h.keeps F (55,0) 1 81 rfl
  have f59 := h.keeps F (59,0) 2 85 rfl
  have x4 := Twine.switch (Balance.extend_anti hm0.symm
    (h.paired (4,0) (1,0) 62 rfl) (Twine.switch q4))
  have x5 := Balance.extend_anti hm1.symm
    (h.paired (1,0) (4,0) 62 rfl) q3
  have x3 := Twine.switch (Balance.extend_anti hm0
    (h.paired (3,0) (0,0) 60 rfl) (Twine.switch q3))
  obtain ⟨R,rp⟩ := Vein.pivot (q:=(10,0)) (b:=(9,0)) (X:=X 6) (Y:=X 74)
    x5 (yes_proj (Q 11))
    ((a 6).tests (11,0) (by decide)) ((a 6).tests (10,0) (by decide))
    ((a 74).tests (11,0) (by decide)) ((a 74).tests (9,0) (by decide))
  obtain ⟨S,sp⟩ := Vein.pivot (q:=(14,0)) (b:=(42,0)) (X:=X 7) (Y:=X 92)
    (anti_flip 1 0 x3) (yes_proj (Q 15))
    ((a 7).tests (15,0) (by decide)) ((a 7).tests (14,0) (by decide))
    ((a 92).tests (15,0) (by decide)) ((a 92).tests (42,0) (by decide))
  obtain ⟨R43,rp43⟩ := Vein.pivot (q:=(10,0)) (b:=(43,0)) (X:=X 6) (Y:=X 74)
    x5 (yes_proj (Q 11))
    ((a 6).tests (11,0) (by decide)) ((a 6).tests (10,0) (by decide))
    ((a 74).tests (11,0) (by decide)) ((a 74).tests (43,0) (by decide))
  obtain ⟨R48,rp48⟩ := Vein.pivot (q:=(10,0)) (b:=(48,0)) (X:=X 6) (Y:=X 74)
    x5 (yes_proj (Q 11))
    ((a 6).tests (11,0) (by decide)) ((a 6).tests (10,0) (by decide))
    ((a 74).tests (11,0) (by decide)) ((a 74).tests (48,0) (by decide))
  have cap10 := Foil.cap_of_test
    (h.tested (19,0) (4,0) (20,0) 10 rfl (by decide) (by decide))
    (h.paired (19,0) (4,0) 10 rfl)
    (h.paired (19,0) (20,0) 10 rfl)
    (h.paired (2,0) (20,0) 97 rfl) (anti_flip 0 0 x4)
  have cap11 := Foil.cap_of_test
    (h.tested (21,1) (5,1) (22,0) 11 rfl (by decide) (by decide))
    (h.paired (21,1) (5,1) 11 rfl)
    (h.paired (21,1) (22,0) 11 rfl)
    (h.paired (1,0) (22,0) 94 rfl) (anti_flip 0 1 x5)
  rw [show g.u (21,1) = -(g.u (21,0)) from g.flipped (21,0)] at cap11
  have rr9 := h.row (3,0) (17,0) (18,0) 8 9
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law9 := Row.law ![3,17,18] rr9
  have rr12 := h.row (23,0) (4,0) (24,0) 12 13
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law12 := Row.law ![23,4,24] rr12
  have rr13 := h.row (4,0) (25,0) (26,0) 14 15
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law13 := Row.law ![4,25,26] rr13
  have rr20 := h.row (35,0) (34,0) (5,0) 17 18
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
      (h.tested (0,1) (34,0) (33,0) 72 rfl (by decide) (by decide))
  have d33x1 : Micro.Paid F (33,0) 0 1 237312 :=
    Micro.gate_at d4x1
      d33x3 (by decide) f4 f33
      (h.paired (4,0) (33,0) 31 rfl) (by decide)
  have d45x1 : Micro.Paid F (45,0) 0 1 257792 :=
    Micro.side d33x1
      (h.tested (0,0) (33,0) (45,0) 71 rfl (by decide) (by decide))
  have d45x3 : Micro.Paid F (45,0) 0 3 409760 :=
    Micro.gate_at d35x3
      d45x1 (by decide) f35 f45
      (h.paired (35,0) (45,0) 40 rfl) (by decide)
  have d10x3 : Micro.Paid F (10,0) 0 3 430240 :=
    Micro.side d45x3
      (h.tested (0,1) (45,0) (10,0) 69 rfl (by decide) (by decide))
  have d10x0 : Micro.Paid F (10,0) 0 0 599968 :=
    Micro.gate_at d5x0
      d10x3 (by decide) f5 f10
      (h.paired (5,0) (10,0) 6 rfl) (by decide)
  have d35x2 : Micro.Paid F (35,0) 1 2 111968 :=
    Micro.full d5x2 (by decide) f35 f34
      (law20 1 2 0 (by decide))
  have d34x2 : Micro.Paid F (34,0) 0 2 111968 :=
    Micro.full d5x2 (by decide) f34 f35
      (law20 0 2 1 (by decide))
  have d33x2 : Micro.Paid F (33,0) 0 2 132448 :=
    Micro.side d34x2
      (h.tested (0,1) (34,0) (33,0) 72 rfl (by decide) (by decide))
  have d33x0 : Micro.Paid F (33,0) 0 0 237312 :=
    Micro.gate_at d4x0
      d33x2 (by decide) f4 f33
      (h.paired (4,0) (33,0) 31 rfl) (by decide)
  have d45x0 : Micro.Paid F (45,0) 0 0 257792 :=
    Micro.side d33x0
      (h.tested (0,0) (33,0) (45,0) 71 rfl (by decide) (by decide))
  have d45x2 : Micro.Paid F (45,0) 0 2 409760 :=
    Micro.gate_at d35x2
      d45x0 (by decide) f35 f45
      (h.paired (35,0) (45,0) 40 rfl) (by decide)
  have d10x2 : Micro.Paid F (10,0) 0 2 430240 :=
    Micro.side d45x2
      (h.tested (0,1) (45,0) (10,0) 69 rfl (by decide) (by decide))
  have d10x1 : Micro.Paid F (10,0) 0 1 599968 :=
    Micro.gate_at d5x1
      d10x2 (by decide) f5 f10
      (h.paired (5,0) (10,0) 6 rfl) (by decide)
  have d26x0 : Micro.Paid F (26,0) 2 0 111968 :=
    Micro.full d4x0 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d9x2 : Micro.Paid F (9,0) 1 2 2409968 :=
    Foil.Tint.skip d5x2 d10x2 (by decide) f10 f9 rp
  have d9x3 : Micro.Paid F (9,0) 1 3 2514832 :=
    Micro.gate_at d3x3
      d9x2 (by decide) f3 f9
      (h.paired (3,0) (9,0) 23 rfl) (by decide)
  have d41x3 : Micro.Paid F (41,0) 1 3 2535312 :=
    Micro.side d9x3
      (h.tested (1,1) (9,0) (41,0) 78 rfl (by decide) (by decide))
  have d41x0 : Micro.Paid F (41,0) 1 0 2799248 :=
    Micro.gate_at d26x0
      d41x3 (by decide) f26 f41
      (h.paired (26,0) (41,0) 33 rfl) (by decide)
  have d14x0 : Micro.Paid F (14,0) 1 0 2819728 :=
    Micro.side d41x0
      (h.tested (1,0) (41,0) (14,0) 77 rfl (by decide) (by decide))
  have d14x1 : Micro.Paid F (14,0) 1 1 2924592 :=
    Micro.gate_at d3x1
      d14x0 (by decide) f3 f14
      (h.paired (3,0) (14,0) 7 rfl) (by decide)
  have d26x2 : Micro.Paid F (26,0) 2 2 111968 :=
    Micro.full d4x2 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d9x0 : Micro.Paid F (9,0) 1 0 2579696 :=
    Foil.Tint.skip d5x0 d10x0 (by decide) f10 f9 rp
  have d9x1 : Micro.Paid F (9,0) 1 1 2684560 :=
    Micro.gate_at d3x1
      d9x0 (by decide) f3 f9
      (h.paired (3,0) (9,0) 23 rfl) (by decide)
  have d41x1 : Micro.Paid F (41,0) 1 1 2705040 :=
    Micro.side d9x1
      (h.tested (1,1) (9,0) (41,0) 78 rfl (by decide) (by decide))
  have d41x2 : Micro.Paid F (41,0) 1 2 2968976 :=
    Micro.gate_at d26x2
      d41x1 (by decide) f26 f41
      (h.paired (26,0) (41,0) 33 rfl) (by decide)
  have d14x2 : Micro.Paid F (14,0) 1 2 2989456 :=
    Micro.side d41x2
      (h.tested (1,0) (41,0) (14,0) 77 rfl (by decide) (by decide))
  have d14x3 : Micro.Paid F (14,0) 1 3 3094320 :=
    Micro.gate_at d3x3
      d14x2 (by decide) f3 f14
      (h.paired (3,0) (14,0) 7 rfl) (by decide)
  have d25x0 : Micro.Paid F (25,0) 0 0 111968 :=
    Micro.full d4x0 (by decide) f25 f26
      (law13 2 0 1 (by decide))
  have d27x0 : Micro.Paid F (27,0) 0 0 132448 :=
    Micro.side d25x0
      (h.tested (0,0) (25,0) (27,0) 66 rfl (by decide) (by decide))
  have d42x1 : Micro.Paid F (42,0) 2 1 4904320 :=
    Foil.Tint.skip d3x1 d14x1 (by decide) f14 f42 sp
  have d42x0 : Micro.Paid F (42,0) 2 0 5076768 :=
    Micro.gate_at d27x0
      d42x1 (by decide) f27 f42
      (h.paired (27,0) (42,0) 34 rfl) (by decide)
  have d16x0 : Micro.Paid F (16,0) 2 0 5097248 :=
    Micro.side d42x0
      (h.tested (2,0) (42,0) (16,0) 89 rfl (by decide) (by decide))
  have d27x3 : Micro.Paid F (27,0) 0 3 302176 :=
    Micro.gate_at d5x3
      d27x0 (by decide) f5 f27
      (h.paired (5,0) (27,0) 27 rfl) (by decide)
  have d42x2 : Micro.Paid F (42,0) 2 2 4969184 :=
    Foil.Tint.skip d3x2 d14x2 (by decide) f14 f42 sp
  have d42x3 : Micro.Paid F (42,0) 2 3 5311360 :=
    Micro.gate_at d27x3
      d42x2 (by decide) f27 f42
      (h.paired (27,0) (42,0) 34 rfl) (by decide)
  have d16x3 : Micro.Paid F (16,0) 2 3 5331840 :=
    Micro.side d42x3
      (h.tested (2,0) (42,0) (16,0) 89 rfl (by decide) (by decide))
  have d16x1 : Micro.Paid F (16,0) 2 1 5436704 :=
    Micro.gate_at d4x1
      d16x3 (by decide) f4 f16
      (h.paired (4,0) (16,0) 26 rfl) (by decide)
  have d16x2 : Micro.Paid F (16,0) 2 2 5202112 :=
    Micro.gate_at d4x2
      d16x0 (by decide) f4 f16
      (h.paired (4,0) (16,0) 26 rfl) (by decide)
  have d19x0 : Micro.Paid F (19,0) 0 0 205000 :=
    Foil.combined (F := F) (x := 0) (i := 0) (j := 1) (m := 2)
      (h.tested (0,0) (19,0) (21,0) 68 rfl (by decide) (by decide))
      f19 (by decide) (cap10.sign rfl) (cap11.sign rfl)
  have d19x1 : Micro.Paid F (19,0) 0 1 205000 :=
    Foil.combined (F := F) (x := 1) (i := 0) (j := 1) (m := 2)
      (h.tested (0,0) (19,0) (21,0) 68 rfl (by decide) (by decide))
      f19 (by decide) (cap10.sign rfl) (cap11.sign rfl)
  have d19x2 : Micro.Paid F (19,0) 0 2 309864 :=
    Micro.gate_at d4x2
      d19x0 (by decide) f4 f19
      (h.paired (4,0) (19,0) 10 rfl) (by decide)
  have d19x3 : Micro.Paid F (19,0) 0 3 309864 :=
    Micro.gate_at d4x3
      d19x1 (by decide) f4 f19
      (h.paired (4,0) (19,0) 10 rfl) (by decide)
  have d21x0 : Micro.Paid F (21,0) 0 0 225480 :=
    Micro.side d19x0
      (h.tested (0,0) (19,0) (21,0) 68 rfl (by decide) (by decide))
  have d21x1 : Micro.Paid F (21,0) 0 1 225480 :=
    Micro.side d19x1
      (h.tested (0,0) (19,0) (21,0) 68 rfl (by decide) (by decide))
  have d21x2 : Micro.Paid F (21,0) 0 2 395208 :=
    Micro.gate_at d5x2
      d21x1 (by decide) f5 f21
      (h.paired (5,0) (21,0) 11 rfl) (by decide)
  have d21x3 : Micro.Paid F (21,0) 0 3 395208 :=
    Micro.gate_at d5x3
      d21x0 (by decide) f5 f21
      (h.paired (5,0) (21,0) 11 rfl) (by decide)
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
  have d48x2 : Micro.Paid F (48,0) 1 2 2409968 :=
    Foil.Tint.skip d5x2 d10x2 (by decide) f10 f48 rp48
  have d48x1 : Micro.Paid F (48,0) 1 1 13323376 :=
    Micro.gate_at d16x1
      d48x2 (by decide) f16 f48
      (h.paired (16,0) (48,0) 44 rfl) (by decide)
  have d49x1 : Micro.Paid F (49,0) 1 1 13343856 :=
    Micro.side d48x1
      (h.tested (1,1) (48,0) (49,0) 73 rfl (by decide) (by decide))
  have d48x0 : Micro.Paid F (48,0) 1 0 2579696 :=
    Foil.Tint.skip d5x0 d10x0 (by decide) f10 f48 rp48
  have d48x3 : Micro.Paid F (48,0) 1 3 13283376 :=
    Micro.gate_at d16x3
      d48x0 (by decide) f16 f48
      (h.paired (16,0) (48,0) 44 rfl) (by decide)
  have d49x3 : Micro.Paid F (49,0) 1 3 13303856 :=
    Micro.side d48x3
      (h.tested (1,1) (48,0) (49,0) 73 rfl (by decide) (by decide))
  have d26x3 : Micro.Paid F (26,0) 2 3 111968 :=
    Micro.full d4x3 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d43x0 : Micro.Paid F (43,0) 1 0 2579696 :=
    Foil.Tint.skip d5x0 d10x0 (by decide) f10 f43 rp43
  have d43x3 : Micro.Paid F (43,0) 1 3 2843632 :=
    Micro.gate_at d26x3
      d43x0 (by decide) f26 f43
      (h.paired (26,0) (43,0) 35 rfl) (by decide)
  have d31x3 : Micro.Paid F (31,0) 1 3 2864112 :=
    Micro.side d43x3
      (h.tested (1,1) (43,0) (31,0) 75 rfl (by decide) (by decide))
  have d31x0 : Micro.Paid F (31,0) 1 0 3033840 :=
    Micro.gate_at d5x0
      d31x3 (by decide) f5 f31
      (h.paired (5,0) (31,0) 29 rfl) (by decide)
  have d24x2 : Micro.Paid F (24,0) 2 2 111968 :=
    Micro.full d4x2 (by decide) f24 f23
      (law12 0 1 2 (by decide))
  have d59x2 : Micro.Paid F (59,0) 2 2 132448 :=
    Micro.side d24x2
      (h.tested (2,1) (24,0) (59,0) 87 rfl (by decide) (by decide))
  have d59x0 : Micro.Paid F (59,0) 2 0 3206288 :=
    Micro.gate_at d31x0
      d59x2 (by decide) f31 f59
      (h.paired (31,0) (59,0) 58 rfl) (by decide)
  have d32x0 : Micro.Paid F (32,0) 2 0 3226768 :=
    Micro.side d59x0
      (h.tested (2,0) (59,0) (32,0) 85 rfl (by decide) (by decide))
  have d24x1 : Micro.Paid F (24,0) 2 1 111968 :=
    Micro.full d4x1 (by decide) f24 f23
      (law12 0 1 2 (by decide))
  have d59x1 : Micro.Paid F (59,0) 2 1 132448 :=
    Micro.side d24x1
      (h.tested (2,1) (24,0) (59,0) 87 rfl (by decide) (by decide))
  have d59x3 : Micro.Paid F (59,0) 2 3 3036560 :=
    Micro.gate_at d31x3
      d59x1 (by decide) f31 f59
      (h.paired (31,0) (59,0) 58 rfl) (by decide)
  have d32x3 : Micro.Paid F (32,0) 2 3 3057040 :=
    Micro.side d59x3
      (h.tested (2,0) (59,0) (32,0) 85 rfl (by decide) (by decide))
  have d32x1 : Micro.Paid F (32,0) 2 1 3161904 :=
    Micro.gate_at d4x1
      d32x3 (by decide) f4 f32
      (h.paired (4,0) (32,0) 30 rfl) (by decide)
  have d32x2 : Micro.Paid F (32,0) 2 2 3331632 :=
    Micro.gate_at d4x2
      d32x0 (by decide) f4 f32
      (h.paired (4,0) (32,0) 30 rfl) (by decide)
  have d17x2 : Micro.Paid F (17,0) 1 2 111968 :=
    Micro.full d3x2 (by decide) f17 f18
      (law9 2 0 1 (by decide))
  have d51x2 : Micro.Paid F (51,0) 1 2 132448 :=
    Micro.side d17x2
      (h.tested (1,0) (17,0) (51,0) 82 rfl (by decide) (by decide))
  have d51x3 : Micro.Paid F (51,0) 1 3 482312 :=
    Micro.gate_at d19x3
      d51x2 (by decide) f19 f51
      (h.paired (19,0) (51,0) 48 rfl) (by decide)
  have d55x3 : Micro.Paid F (55,0) 1 3 502792 :=
    Micro.side d51x3
      (h.tested (1,1) (51,0) (55,0) 81 rfl (by decide) (by decide))
  have d18x3 : Micro.Paid F (18,0) 2 3 111968 :=
    Micro.full d3x3 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d37x3 : Micro.Paid F (37,0) 0 3 1173872 :=
    Micro.part_at d55x3
      d18x3 (by decide)
      f18 f37
      (h.tested (55,0) (18,0) (37,0) 22 rfl (by decide) (by decide))
      (by decide)
  have d37x0 : Micro.Paid F (37,0) 0 0 1343600 :=
    Micro.gate_at d5x0
      d37x3 (by decide) f5 f37
      (h.paired (5,0) (37,0) 19 rfl) (by decide)
  have d17x0 : Micro.Paid F (17,0) 1 0 111968 :=
    Micro.full d3x0 (by decide) f17 f18
      (law9 2 0 1 (by decide))
  have d51x0 : Micro.Paid F (51,0) 1 0 132448 :=
    Micro.side d17x0
      (h.tested (1,0) (17,0) (51,0) 82 rfl (by decide) (by decide))
  have d51x1 : Micro.Paid F (51,0) 1 1 377448 :=
    Micro.gate_at d19x1
      d51x0 (by decide) f19 f51
      (h.paired (19,0) (51,0) 48 rfl) (by decide)
  have d55x1 : Micro.Paid F (55,0) 1 1 397928 :=
    Micro.side d51x1
      (h.tested (1,1) (51,0) (55,0) 81 rfl (by decide) (by decide))
  have d18x1 : Micro.Paid F (18,0) 2 1 111968 :=
    Micro.full d3x1 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d37x1 : Micro.Paid F (37,0) 0 1 964144 :=
    Micro.part_at d55x1
      d18x1 (by decide)
      f18 f37
      (h.tested (55,0) (18,0) (37,0) 22 rfl (by decide) (by decide))
      (by decide)
  have d37x2 : Micro.Paid F (37,0) 0 2 1133872 :=
    Micro.gate_at d5x2
      d37x1 (by decide) f5 f37
      (h.paired (5,0) (37,0) 19 rfl) (by decide)
  have d24x0 : Micro.Paid F (24,0) 2 0 111968 :=
    Micro.full d4x0 (by decide) f24 f23
      (law12 0 1 2 (by decide))
  have a16t0 : Slide T (10891840*δ) (g.u (0,0)) (g.u (16,0)) true :=
    (Micro.collect (i:=2) (j:=0) (by decide)
    (Micro.raise (t:=5436704) d16x0 (by decide))
    (Micro.raise (t:=5436704) d16x1 (by decide))
    (Micro.raise (t:=5436704) d16x2 (by decide))
    (Micro.raise (t:=5436704) d16x3 (by decide))).mono (by push_cast; linarith only)
  have d40x3 : Micro.Paid F (40,0) 1 3 38296704 :=
    Lace.divide d16x3 d3x3 f3 f40 (yes_proj (Q 39)) cp
      ((a 20).tests (39,0) (by decide)) ((a 20).tests (40,0) (by decide))
      ((a 61).tests (39,0) (by decide)) ((a 61).tests (3,0) (by decide))
      (anti_flip 1 0 a16t0)
  have d40x0 : Micro.Paid F (40,0) 1 0 38560640 :=
    Micro.gate_at d24x0
      d40x3 (by decide) f24 f40
      (h.paired (24,0) (40,0) 46 rfl) (by decide)
  have d40x2 : Micro.Paid F (40,0) 1 2 38166976 :=
    Lace.divide d16x2 d3x2 f3 f40 (yes_proj (Q 39)) cp
      ((a 20).tests (39,0) (by decide)) ((a 20).tests (40,0) (by decide))
      ((a 61).tests (39,0) (by decide)) ((a 61).tests (3,0) (by decide))
      (anti_flip 1 0 a16t0)
  have d40x1 : Micro.Paid F (40,0) 1 1 38430912 :=
    Micro.gate_at d24x1
      d40x2 (by decide) f24 f40
      (h.paired (24,0) (40,0) 46 rfl) (by decide)
  have d49x0 : Micro.Paid F (49,0) 1 0 13983824 :=
    Micro.gate_at d10x0
      d49x1 (by decide) f10 f49
      (h.paired (10,0) (49,0) 21 rfl) (by decide)
  have d49x2 : Micro.Paid F (49,0) 1 2 13774096 :=
    Micro.gate_at d10x2
      d49x3 (by decide) f10 f49
      (h.paired (10,0) (49,0) 21 rfl) (by decide)
  have d18x0 : Micro.Paid F (18,0) 2 0 111968 :=
    Micro.full d3x0 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d55x0 : Micro.Paid F (55,0) 1 0 766728 :=
    Micro.gate_at d18x0
      d55x3 (by decide) f18 f55
      (h.paired (18,0) (55,0) 22 rfl) (by decide)
  have d18x2 : Micro.Paid F (18,0) 2 2 111968 :=
    Micro.full d3x2 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d55x2 : Micro.Paid F (55,0) 1 2 661864 :=
    Micro.gate_at d18x2
      d55x1 (by decide) f18 f55
      (h.paired (18,0) (55,0) 22 rfl) (by decide)
  have a5t1 : Slide T (148160*δ) (g.u (1,0)) (g.u (5,0)) true :=
    (Micro.collect (i:=2) (j:=1) (by decide)
    (Micro.raise (t:=64864) d5x0 (by decide))
    (Micro.raise (t:=64864) d5x1 (by decide))
    (Micro.raise (t:=64864) d5x2 (by decide))
    (Micro.raise (t:=64864) d5x3 (by decide))).mono (by push_cast; linarith only)
  have a10t1 : Slide T (1218368*δ) (g.u (1,0)) (g.u (10,0)) true :=
    (Micro.collect (i:=0) (j:=1) (by decide)
    (Micro.raise (t:=599968) d10x0 (by decide))
    (Micro.raise (t:=599968) d10x1 (by decide))
    (Micro.raise (t:=599968) d10x2 (by decide))
    (Micro.raise (t:=599968) d10x3 (by decide))).mono (by push_cast; linarith only)
  have a3t2 : Slide T (148160*δ) (g.u (2,0)) (g.u (3,0)) true :=
    (Micro.collect (i:=0) (j:=2) (by decide)
    (Micro.raise (t:=64864) d3x0 (by decide))
    (Micro.raise (t:=64864) d3x1 (by decide))
    (Micro.raise (t:=64864) d3x2 (by decide))
    (Micro.raise (t:=64864) d3x3 (by decide))).mono (by push_cast; linarith only)
  have a14t2 : Slide T (6207072*δ) (g.u (2,0)) (g.u (14,0)) true :=
    (Micro.collect (i:=1) (j:=2) (by decide)
    (Micro.raise (t:=3094320) d14x0 (by decide))
    (Micro.raise (t:=3094320) d14x1 (by decide))
    (Micro.raise (t:=3094320) d14x2 (by decide))
    (Micro.raise (t:=3094320) d14x3 (by decide))).mono (by push_cast; linarith only)
  have a19t2 : Slide T (638160*δ) (g.u (2,0)) (g.u (19,0)) true :=
    (Micro.collect (i:=0) (j:=2) (by decide)
    (Micro.raise (t:=309864) d19x0 (by decide))
    (Micro.raise (t:=309864) d19x1 (by decide))
    (Micro.raise (t:=309864) d19x2 (by decide))
    (Micro.raise (t:=309864) d19x3 (by decide))).mono (by push_cast; linarith only)
  have a4t2 : Slide T (148160*δ) (g.u (2,0)) (g.u (4,0)) true :=
    (Micro.collect (i:=1) (j:=2) (by decide)
    (Micro.raise (t:=64864) d4x0 (by decide))
    (Micro.raise (t:=64864) d4x1 (by decide))
    (Micro.raise (t:=64864) d4x2 (by decide))
    (Micro.raise (t:=64864) d4x3 (by decide))).mono (by push_cast; linarith only)
  have a21t1 : Slide T (808848*δ) (g.u (1,0)) (g.u (21,0)) true :=
    (Micro.collect (i:=0) (j:=1) (by decide)
    (Micro.raise (t:=395208) d21x0 (by decide))
    (Micro.raise (t:=395208) d21x1 (by decide))
    (Micro.raise (t:=395208) d21x2 (by decide))
    (Micro.raise (t:=395208) d21x3 (by decide))).mono (by push_cast; linarith only)
  have a3t1 : Slide T (148160*δ) (g.u (1,0)) (g.u (3,0)) true :=
    (Micro.collect (i:=0) (j:=1) (by decide)
    (Micro.raise (t:=64864) d3x0 (by decide))
    (Micro.raise (t:=64864) d3x1 (by decide))
    (Micro.raise (t:=64864) d3x2 (by decide))
    (Micro.raise (t:=64864) d3x3 (by decide))).mono (by push_cast; linarith only)
  have a37t1 : Slide T (2705632*δ) (g.u (1,0)) (g.u (37,0)) true :=
    (Micro.collect (i:=0) (j:=1) (by decide)
    (Micro.raise (t:=1343600) d37x0 (by decide))
    (Micro.raise (t:=1343600) d37x1 (by decide))
    (Micro.raise (t:=1343600) d37x2 (by decide))
    (Micro.raise (t:=1343600) d37x3 (by decide))).mono (by push_cast; linarith only)
  have a40t0 : Slide T (77139712*δ) (g.u (0,0)) (g.u (40,0)) true :=
    (Micro.collect (i:=1) (j:=0) (by decide)
    (Micro.raise (t:=38560640) d40x0 (by decide))
    (Micro.raise (t:=38560640) d40x1 (by decide))
    (Micro.raise (t:=38560640) d40x2 (by decide))
    (Micro.raise (t:=38560640) d40x3 (by decide))).mono (by push_cast; linarith only)
  have a49t2 : Slide T (27986080*δ) (g.u (2,0)) (g.u (49,0)) true :=
    (Micro.collect (i:=1) (j:=2) (by decide)
    (Micro.raise (t:=13983824) d49x0 (by decide))
    (Micro.raise (t:=13983824) d49x1 (by decide))
    (Micro.raise (t:=13983824) d49x2 (by decide))
    (Micro.raise (t:=13983824) d49x3 (by decide))).mono (by push_cast; linarith only)
  have a10t2 : Slide T (1218368*δ) (g.u (2,0)) (g.u (10,0)) true :=
    (Micro.collect (i:=0) (j:=2) (by decide)
    (Micro.raise (t:=599968) d10x0 (by decide))
    (Micro.raise (t:=599968) d10x1 (by decide))
    (Micro.raise (t:=599968) d10x2 (by decide))
    (Micro.raise (t:=599968) d10x3 (by decide))).mono (by push_cast; linarith only)
  have a55t2 : Slide T (1551888*δ) (g.u (2,0)) (g.u (55,0)) true :=
    (Micro.collect (i:=1) (j:=2) (by decide)
    (Micro.raise (t:=766728) d55x0 (by decide))
    (Micro.raise (t:=766728) d55x1 (by decide))
    (Micro.raise (t:=766728) d55x2 (by decide))
    (Micro.raise (t:=766728) d55x3 (by decide))).mono (by push_cast; linarith only)
  have a37t2 : Slide T (2705632*δ) (g.u (2,0)) (g.u (37,0)) true :=
    (Micro.collect (i:=0) (j:=2) (by decide)
    (Micro.raise (t:=1343600) d37x0 (by decide))
    (Micro.raise (t:=1343600) d37x1 (by decide))
    (Micro.raise (t:=1343600) d37x2 (by decide))
    (Micro.raise (t:=1343600) d37x3 (by decide))).mono (by push_cast; linarith only)
  have side23 : Slide T (242368*δ) (g.u (2,0)) (g.u (23,0)) true :=
    (Micro.collect (i:=0) (j:=2) (by decide)
    (Micro.raise (t:=111968) d23x0 (by decide))
    (Micro.raise (t:=111968) d23x1 (by decide))
    (Micro.raise (t:=111968) d23x2 (by decide))
    (Micro.raise (t:=111968) d23x3 (by decide))).mono (by push_cast; linarith only)
  have side32 : Slide T (6681696*δ) (g.u (0,0)) (g.u (32,0)) true :=
    (Micro.collect (i:=2) (j:=0) (by decide)
    (Micro.raise (t:=3331632) d32x0 (by decide))
    (Micro.raise (t:=3331632) d32x1 (by decide))
    (Micro.raise (t:=3331632) d32x2 (by decide))
    (Micro.raise (t:=3331632) d32x3 (by decide))).mono (by push_cast; linarith only)
  have endcap := Lace.endpoint
    (h.tested (23,0) (0,0) (60,0) 67 rfl (by decide) (by decide))
    (h.paired (23,0) (0,0) 67 rfl)
    (h.paired (23,0) (60,0) 67 rfl)
    (h.paired (60,0) (32,0) 59 rfl)
    (h.paired (2,0) (32,0) 85 rfl)
    side23 side32 (by norm_num)
  have same (i : Fin 61) (e : (find i).stage ≤ 0) : standin Q find 0 0 i = Q i := if_pos e
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Foil.arc a5t1 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · exact Foil.arc a10t1 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · exact Foil.arc a3t2 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · exact Foil.arc a14t2 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · exact Foil.arc a19t2 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · exact Foil.arc a4t2 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · exact Foil.arc a21t1 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · exact Foil.arc a3t1 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · exact Foil.arc a37t1 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · exact Foil.arc a16t0 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · exact Foil.arc a40t0 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · exact Foil.arc a49t2 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · exact Foil.arc a10t2 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · exact Foil.arc a55t2 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · exact Foil.arc a37t2 (same _ (by decide)) (same _ (by decide)) (by linarith only [g.nonneg])
  · intro x y
    have u := Refine.slot g (signed_pair x y endcap)
    simp only [Clip.read,same 0 (by decide),same 23 (by decide),same 60 (by decide)] at u
    exact u.mono (by linarith only [g.nonneg])

end
end MIPStar.Connes.Phase3Wing.Lace.Line
