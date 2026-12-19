import Connes.Phase3Wing.VeinPalette
import Connes.Phase3Wing.VeinPivot
import Connes.Phase3Wing.Micro
import Connes.Phase3Wing.LaceData

/-! The activation tests on the original scheme. Use the two
raw rows for each missing bit and keep all comparisons on the
initial layer. -/
namespace MIPStar.Connes.Phase3Wing.Lace.Line
open Matrix AltPort Square Trit Clip Cross Prism Balance Taper.Line
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000

theorem base16 {d k : ℕ} {T : Rect d k} {Q : Clip.Bits 61 k} {δ : ℝ}
    {X : Fin 98 → Obs d} (g : Registers T (standin Q find 0 0) δ)
    (h : Vein.Evidence g (cut scheme find 0)) (a : Raw T Q X scheme (12/5*δ)) :
    Slide T (10891840*δ) (g.u (0,0)) (g.u (16,0)) true := by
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
  have x5 := Balance.extend_anti hm1.symm (h.paired (1,0) (4,0) 62 rfl) q3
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
  have f3 := h.keeps F (3,0) 0 60 rfl
  have f4 := h.keeps F (4,0) 1 62 rfl
  have f5 := h.keeps F (5,0) 2 64 rfl
  have f9 := h.keeps F (9,0) 1 74 rfl
  have f10 := h.keeps F (10,0) 0 69 rfl
  have f14 := h.keeps F (14,0) 1 77 rfl
  have f16 := h.keeps F (16,0) 2 89 rfl
  have f25 := h.keeps F (25,0) 0 66 rfl
  have f26 := h.keeps F (26,0) 2 96 rfl
  have f27 := h.keeps F (27,0) 0 66 rfl
  have f33 := h.keeps F (33,0) 0 71 rfl
  have f34 := h.keeps F (34,0) 0 72 rfl
  have f35 := h.keeps F (35,0) 1 95 rfl
  have f41 := h.keeps F (41,0) 1 77 rfl
  have f42 := h.keeps F (42,0) 2 89 rfl
  have f45 := h.keeps F (45,0) 0 69 rfl
  have rr13 := h.row (4,0) (25,0) (26,0) 14 15
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law13 := Row.law ![4,25,26] rr13
  have rr20 := h.row (35,0) (34,0) (5,0) 17 18
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law20 := Row.law ![35,34,5] rr20
  have d4x0 : Micro.Paid F (4,0) 1 0 64864 :=
    Micro.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 0
  have d25x0 : Micro.Paid F (25,0) 0 0 111968 :=
    Micro.full d4x0 (by decide) f25 f26
      (law13 2 0 1 (by decide))
  have d27x0 : Micro.Paid F (27,0) 0 0 132448 :=
    Micro.side d25x0
      (h.tested (0,0) (25,0) (27,0) 66 rfl (by decide) (by decide))
  have d3x1 : Micro.Paid F (3,0) 0 1 64864 :=
    Micro.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 1
  have d26x0 : Micro.Paid F (26,0) 2 0 111968 :=
    Micro.full d4x0 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d3x3 : Micro.Paid F (3,0) 0 3 64864 :=
    Micro.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 3
  have d5x2 : Micro.Paid F (5,0) 2 2 64864 :=
    Micro.begin_at (j := 0) f5 q5 (by decide) 2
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
  have d42x1 : Micro.Paid F (42,0) 2 1 4904320 :=
    Foil.Tint.skip d3x1 d14x1 (by decide) f14 f42 sp
  have d42x0 : Micro.Paid F (42,0) 2 0 5076768 :=
    Micro.gate_at d27x0
      d42x1 (by decide) f27 f42
      (h.paired (27,0) (42,0) 34 rfl) (by decide)
  have d16x0 : Micro.Paid F (16,0) 2 0 5097248 :=
    Micro.side d42x0
      (h.tested (2,0) (42,0) (16,0) 89 rfl (by decide) (by decide))
  have d4x1 : Micro.Paid F (4,0) 1 1 64864 :=
    Micro.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 1
  have d5x3 : Micro.Paid F (5,0) 2 3 64864 :=
    Micro.begin_at (j := 0) f5 q5 (by decide) 3
  have d27x3 : Micro.Paid F (27,0) 0 3 302176 :=
    Micro.gate_at d5x3
      d27x0 (by decide) f5 f27
      (h.paired (5,0) (27,0) 27 rfl) (by decide)
  have d3x2 : Micro.Paid F (3,0) 0 2 64864 :=
    Micro.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 2
  have d4x2 : Micro.Paid F (4,0) 1 2 64864 :=
    Micro.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 2
  have d26x2 : Micro.Paid F (26,0) 2 2 111968 :=
    Micro.full d4x2 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d5x0 : Micro.Paid F (5,0) 2 0 64864 :=
    Micro.begin_at (j := 0) f5 q5 (by decide) 0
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
  have a16t0 := Micro.collect (i:=2) (j:=0) (by decide)
    (Micro.raise (t:=5436704) d16x0 (by decide))
    (Micro.raise (t:=5436704) d16x1 (by decide))
    (Micro.raise (t:=5436704) d16x2 (by decide))
    (Micro.raise (t:=5436704) d16x3 (by decide))
  exact a16t0.mono (by push_cast; linarith only)

#print axioms base16
end MIPStar.Connes.Phase3Wing.Lace.Line
