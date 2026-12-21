import Deprecated.Connes.Phase3Wing.EarlyPass
import Connes.Twine.Rate
import Connes.Taper.Combine

/-! Directional constraints established before paying for the final
mirrors. Three more anticommutators are already available from the
activation proofs. This leaves fourteen comparisons to collect. -/
namespace MIPStar.Connes.Phase3Wing
open Square Prism Matrix AltPort Trit Clip Cross Taper BlockWing.Span
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits 61 k}
set_option maxRecDepth 65536
set_option maxHeartbeats 4300000

def needed : List (Fin 61 × Fin 61) :=
  [(1,5),(1,10),(2,3),(2,14),(2,19),(2,4),(1,21),(1,3),
   (2,38),(2,37),(0,16),(1,37),(1,18),(0,32)]

def Angles (g : Registers T Q δ) (a : ℝ) :=
  ∀ z ∈ needed, Slide T a (g.u (z.1,0)) (g.u (z.2,0)) true

theorem collect {g : Registers T Q δ} {F : Scene g} {p : Pin 61} {i j : J}
    (e : i ≠ j) (a : Tick F p i 0 199) (b : Tick F p i 1 199)
    (c : Tick F p i 2 199) (d : Tick F p i 3 199) :
    Slide T (210000000*δ) (g.u (F.addr j,0)) (g.u p) true := by
  have h : ∀ x, F.Direction p x (adj x i) (price δ 199) := by
    intro x
    fin_cases x
    · exact a
    · exact b
    · exact c
    · exact d
  exact (Scene.collect h e).mono (by unfold price; push_cast; linarith only [g.nonneg])

theorem directions (g : Registers T Q δ) (h : Verified g (cut scheme early 1)) :
    Angles g (210000000*δ) := by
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
  have f11 := h.keeps F (11,0) 1 12 rfl
  have f13 := h.keeps F (13,0) 2 32 rfl
  have f14 := h.keeps F (14,0) 1 14 rfl
  have f15 := h.keeps F (15,0) 2 31 rfl
  have f16 := h.keeps F (16,0) 2 30 rfl
  have f17 := h.keeps F (17,0) 1 18 rfl
  have f18 := h.keeps F (18,0) 2 33 rfl
  have f19 := h.keeps F (19,0) 0 6 rfl
  have f21 := h.keeps F (21,0) 0 6 rfl
  have f23 := h.keeps F (23,0) 0 68 rfl
  have f24 := h.keeps F (24,0) 2 27 rfl
  have f25 := h.keeps F (25,0) 0 4 rfl
  have f26 := h.keeps F (26,0) 2 72 rfl
  have f27 := h.keeps F (27,0) 0 4 rfl
  have f31 := h.keeps F (31,0) 1 13 rfl
  have f32 := h.keeps F (32,0) 2 26 rfl
  have f33 := h.keeps F (33,0) 0 8 rfl
  have f34 := h.keeps F (34,0) 0 9 rfl
  have f35 := h.keeps F (35,0) 1 84 rfl
  have f37 := h.keeps F (37,0) 0 88 rfl
  have f38 := h.keeps F (38,0) 1 22 rfl
  have f41 := h.keeps F (41,0) 1 14 rfl
  have f42 := h.keeps F (42,0) 2 30 rfl
  have f43 := h.keeps F (43,0) 1 12 rfl
  have f45 := h.keeps F (45,0) 0 7 rfl
  have f51 := h.keeps F (51,0) 1 18 rfl
  have f53 := h.keeps F (53,0) 1 19 rfl
  have f54 := h.keeps F (54,0) 2 32 rfl
  have f59 := h.keeps F (59,0) 2 26 rfl
  have x4 := Twine.switch (extend_anti hm0.symm
    (h.paired (4,0) (1,0) 10 rfl) (Twine.switch q4))
  have x5 := extend_anti hm1.symm
    (h.paired (1,0) (4,0) 10 rfl) q3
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
  have d3x0 : Tick F (3,0) 0 0 0 :=
    Tick.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 0
  have d3x1 : Tick F (3,0) 0 1 0 :=
    Tick.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 1
  have d3x2 : Tick F (3,0) 0 2 0 :=
    Tick.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 2
  have d3x3 : Tick F (3,0) 0 3 0 :=
    Tick.begin_at (j := 1) f3 (Slide.mono q3 hs) (by decide) 3
  have d4x0 : Tick F (4,0) 1 0 0 :=
    Tick.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 0
  have d4x1 : Tick F (4,0) 1 1 0 :=
    Tick.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 1
  have d4x2 : Tick F (4,0) 1 2 0 :=
    Tick.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 2
  have d4x3 : Tick F (4,0) 1 3 0 :=
    Tick.begin_at (j := 0) f4 (Slide.mono q4 hs) (by decide) 3
  have d5x0 : Tick F (5,0) 2 0 0 :=
    Tick.begin_at (j := 0) f5 q5 (by decide) 0
  have d5x1 : Tick F (5,0) 2 1 0 :=
    Tick.begin_at (j := 0) f5 q5 (by decide) 1
  have d5x2 : Tick F (5,0) 2 2 0 :=
    Tick.begin_at (j := 0) f5 q5 (by decide) 2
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
  have d10x1 : Tick F (10,0) 0 1 12 :=
    Twine.gate_at d5x1
      d10x2 (by decide) f5 f10
      (h.paired (5,0) (10,0) 46 rfl) (by decide)
  have d26x0 : Tick F (26,0) 2 0 1 :=
    Tick.full d4x0 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d11x2 : Tick F (11,0) 1 2 12 :=
    Twine.part_at d5x2
      d10x2 (by decide)
      f10 f11
      (h.tested (5,0) (10,0) (11,0) 46 rfl (by decide) (by decide))
      (by decide)
  have d9x2 : Tick F (9,0) 1 2 13 :=
    Tick.side d11x2
      (h.tested (1,0) (11,0) (9,0) 12 rfl (by decide) (by decide))
  have d9x3 : Tick F (9,0) 1 3 15 :=
    Twine.gate_at d3x3
      d9x2 (by decide) f3 f9
      (h.paired (3,0) (9,0) 37 rfl) (by decide)
  have d41x3 : Tick F (41,0) 1 3 16 :=
    Tick.side d9x3
      (h.tested (1,1) (9,0) (41,0) 21 rfl (by decide) (by decide))
  have d41x0 : Tick F (41,0) 1 0 21 :=
    Twine.gate_at d26x0
      d41x3 (by decide) f26 f41
      (h.paired (26,0) (41,0) 95 rfl) (by decide)
  have d14x0 : Tick F (14,0) 1 0 22 :=
    Tick.side d41x0
      (h.tested (1,0) (41,0) (14,0) 14 rfl (by decide) (by decide))
  have d14x1 : Tick F (14,0) 1 1 24 :=
    Twine.gate_at d3x1
      d14x0 (by decide) f3 f14
      (h.paired (3,0) (14,0) 36 rfl) (by decide)
  have d26x2 : Tick F (26,0) 2 2 1 :=
    Tick.full d4x2 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d11x0 : Tick F (11,0) 1 0 15 :=
    Twine.part_at d5x0
      d10x0 (by decide)
      f10 f11
      (h.tested (5,0) (10,0) (11,0) 46 rfl (by decide) (by decide))
      (by decide)
  have d9x0 : Tick F (9,0) 1 0 16 :=
    Tick.side d11x0
      (h.tested (1,0) (11,0) (9,0) 12 rfl (by decide) (by decide))
  have d9x1 : Tick F (9,0) 1 1 18 :=
    Twine.gate_at d3x1
      d9x0 (by decide) f3 f9
      (h.paired (3,0) (9,0) 37 rfl) (by decide)
  have d41x1 : Tick F (41,0) 1 1 19 :=
    Tick.side d9x1
      (h.tested (1,1) (9,0) (41,0) 21 rfl (by decide) (by decide))
  have d41x2 : Tick F (41,0) 1 2 24 :=
    Twine.gate_at d26x2
      d41x1 (by decide) f26 f41
      (h.paired (26,0) (41,0) 95 rfl) (by decide)
  have d14x2 : Tick F (14,0) 1 2 25 :=
    Tick.side d41x2
      (h.tested (1,0) (41,0) (14,0) 14 rfl (by decide) (by decide))
  have d14x3 : Tick F (14,0) 1 3 27 :=
    Twine.gate_at d3x3
      d14x2 (by decide) f3 f14
      (h.paired (3,0) (14,0) 36 rfl) (by decide)
  have d25x0 : Tick F (25,0) 0 0 1 :=
    Tick.full d4x0 (by decide) f25 f26
      (law13 2 0 1 (by decide))
  have d27x0 : Tick F (27,0) 0 0 2 :=
    Tick.side d25x0
      (h.tested (0,0) (25,0) (27,0) 4 rfl (by decide) (by decide))
  have d15x1 : Tick F (15,0) 2 1 27 :=
    Twine.part_at d3x1
      d14x1 (by decide)
      f14 f15
      (h.tested (3,0) (14,0) (15,0) 36 rfl (by decide) (by decide))
      (by decide)
  have d42x1 : Tick F (42,0) 2 1 28 :=
    Tick.side d15x1
      (h.tested (2,1) (15,0) (42,0) 31 rfl (by decide) (by decide))
  have d42x0 : Tick F (42,0) 2 0 32 :=
    Twine.gate_at d27x0
      d42x1 (by decide) f27 f42
      (h.paired (27,0) (42,0) 75 rfl) (by decide)
  have d16x0 : Tick F (16,0) 2 0 33 :=
    Tick.side d42x0
      (h.tested (2,0) (42,0) (16,0) 30 rfl (by decide) (by decide))
  have d27x3 : Tick F (27,0) 0 3 5 :=
    Twine.gate_at d5x3
      d27x0 (by decide) f5 f27
      (h.paired (5,0) (27,0) 47 rfl) (by decide)
  have d15x2 : Tick F (15,0) 2 2 28 :=
    Twine.part_at d3x2
      d14x2 (by decide)
      f14 f15
      (h.tested (3,0) (14,0) (15,0) 36 rfl (by decide) (by decide))
      (by decide)
  have d42x2 : Tick F (42,0) 2 2 29 :=
    Tick.side d15x2
      (h.tested (2,1) (15,0) (42,0) 31 rfl (by decide) (by decide))
  have d42x3 : Tick F (42,0) 2 3 36 :=
    Twine.gate_at d27x3
      d42x2 (by decide) f27 f42
      (h.paired (27,0) (42,0) 75 rfl) (by decide)
  have d16x3 : Tick F (16,0) 2 3 37 :=
    Tick.side d42x3
      (h.tested (2,0) (42,0) (16,0) 30 rfl (by decide) (by decide))
  have d16x1 : Tick F (16,0) 2 1 39 :=
    Twine.gate_at d4x1
      d16x3 (by decide) f4 f16
      (h.paired (4,0) (16,0) 57 rfl) (by decide)
  have d16x2 : Tick F (16,0) 2 2 35 :=
    Twine.gate_at d4x2
      d16x0 (by decide) f4 f16
      (h.paired (4,0) (16,0) 57 rfl) (by decide)
  have d18x0 : Tick F (18,0) 2 0 1 :=
    Tick.full d3x0 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d18x1 : Tick F (18,0) 2 1 1 :=
    Tick.full d3x1 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d18x2 : Tick F (18,0) 2 2 1 :=
    Tick.full d3x2 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d18x3 : Tick F (18,0) 2 3 1 :=
    Tick.full d3x3 (by decide) f18 f17
      (law9 1 0 2 (by decide))
  have d19x0 : Tick F (19,0) 0 0 23 :=
    combined (F := F) (x := 0) (i := 0) (j := 1) (m := 2)
      (h.tested (0,0) (19,0) (21,0) 6 rfl (by decide) (by decide))
      f19 (by decide) (cap10.sign rfl) (cap11.sign rfl)
  have d19x1 : Tick F (19,0) 0 1 23 :=
    combined (F := F) (x := 1) (i := 0) (j := 1) (m := 2)
      (h.tested (0,0) (19,0) (21,0) 6 rfl (by decide) (by decide))
      f19 (by decide) (cap10.sign rfl) (cap11.sign rfl)
  have d19x2 : Tick F (19,0) 0 2 25 :=
    Twine.gate_at d4x2
      d19x0 (by decide) f4 f19
      (h.paired (4,0) (19,0) 58 rfl) (by decide)
  have d19x3 : Tick F (19,0) 0 3 25 :=
    Twine.gate_at d4x3
      d19x1 (by decide) f4 f19
      (h.paired (4,0) (19,0) 58 rfl) (by decide)
  have d21x0 : Tick F (21,0) 0 0 24 :=
    Tick.side d19x0
      (h.tested (0,0) (19,0) (21,0) 6 rfl (by decide) (by decide))
  have d21x1 : Tick F (21,0) 0 1 24 :=
    Tick.side d19x1
      (h.tested (0,0) (19,0) (21,0) 6 rfl (by decide) (by decide))
  have d21x2 : Tick F (21,0) 0 2 27 :=
    Twine.gate_at d5x2
      d21x1 (by decide) f5 f21
      (h.paired (5,0) (21,0) 63 rfl) (by decide)
  have d21x3 : Tick F (21,0) 0 3 27 :=
    Twine.gate_at d5x3
      d21x0 (by decide) f5 f21
      (h.paired (5,0) (21,0) 63 rfl) (by decide)
  have d26x3 : Tick F (26,0) 2 3 1 :=
    Tick.full d4x3 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d43x0 : Tick F (43,0) 1 0 16 :=
    Tick.side d11x0
      (h.tested (1,0) (11,0) (43,0) 12 rfl (by decide) (by decide))
  have d43x3 : Tick F (43,0) 1 3 21 :=
    Twine.gate_at d26x3
      d43x0 (by decide) f26 f43
      (h.paired (26,0) (43,0) 73 rfl) (by decide)
  have d31x3 : Tick F (31,0) 1 3 22 :=
    Tick.side d43x3
      (h.tested (1,1) (43,0) (31,0) 13 rfl (by decide) (by decide))
  have d31x0 : Tick F (31,0) 1 0 25 :=
    Twine.gate_at d5x0
      d31x3 (by decide) f5 f31
      (h.paired (5,0) (31,0) 44 rfl) (by decide)
  have d24x2 : Tick F (24,0) 2 2 1 :=
    Tick.full d4x2 (by decide) f24 f23
      (law12 0 1 2 (by decide))
  have d59x2 : Tick F (59,0) 2 2 2 :=
    Tick.side d24x2
      (h.tested (2,1) (24,0) (59,0) 27 rfl (by decide) (by decide))
  have d59x0 : Tick F (59,0) 2 0 29 :=
    Twine.gate_at d31x0
      d59x2 (by decide) f31 f59
      (h.paired (31,0) (59,0) 78 rfl) (by decide)
  have d32x0 : Tick F (32,0) 2 0 30 :=
    Tick.side d59x0
      (h.tested (2,0) (59,0) (32,0) 26 rfl (by decide) (by decide))
  have d24x1 : Tick F (24,0) 2 1 1 :=
    Tick.full d4x1 (by decide) f24 f23
      (law12 0 1 2 (by decide))
  have d59x1 : Tick F (59,0) 2 1 2 :=
    Tick.side d24x1
      (h.tested (2,1) (24,0) (59,0) 27 rfl (by decide) (by decide))
  have d59x3 : Tick F (59,0) 2 3 26 :=
    Twine.gate_at d31x3
      d59x1 (by decide) f31 f59
      (h.paired (31,0) (59,0) 78 rfl) (by decide)
  have d32x3 : Tick F (32,0) 2 3 27 :=
    Tick.side d59x3
      (h.tested (2,0) (59,0) (32,0) 26 rfl (by decide) (by decide))
  have d32x1 : Tick F (32,0) 2 1 29 :=
    Twine.gate_at d4x1
      d32x3 (by decide) f4 f32
      (h.paired (4,0) (32,0) 81 rfl) (by decide)
  have d32x2 : Tick F (32,0) 2 2 32 :=
    Twine.gate_at d4x2
      d32x0 (by decide) f4 f32
      (h.paired (4,0) (32,0) 81 rfl) (by decide)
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
  have d17x2 : Tick F (17,0) 1 2 1 :=
    Tick.full d3x2 (by decide) f17 f18
      (law9 2 0 1 (by decide))
  have d51x2 : Tick F (51,0) 1 2 2 :=
    Tick.side d17x2
      (h.tested (1,0) (17,0) (51,0) 18 rfl (by decide) (by decide))
  have d51x3 : Tick F (51,0) 1 3 29 :=
    Twine.gate_at d19x3
      d51x2 (by decide) f19 f51
      (h.paired (19,0) (51,0) 59 rfl) (by decide)
  have d53x3 : Tick F (53,0) 1 3 30 :=
    Tick.side d51x3
      (h.tested (1,1) (51,0) (53,0) 19 rfl (by decide) (by decide))
  have d53x0 : Tick F (53,0) 1 0 91 :=
    Twine.gate_at d13x0
      d53x3 (by decide) f13 f53
      (h.paired (13,0) (53,0) 55 rfl) (by decide)
  have d38x0 : Tick F (38,0) 1 0 92 :=
    Tick.side d53x0
      (h.tested (1,0) (53,0) (38,0) 22 rfl (by decide) (by decide))
  have d37x0 : Tick F (37,0) 0 0 187 :=
    Twine.part_at d38x0
      d5x0 (by decide)
      f5 f37
      (h.tested (38,0) (5,0) (37,0) 90 rfl (by decide) (by decide))
      (by decide)
  have d13x2 : Tick F (13,0) 2 2 31 :=
    Twine.gate_at d4x2
      d13x0 (by decide) f4 f13
      (h.paired (4,0) (13,0) 43 rfl) (by decide)
  have d17x0 : Tick F (17,0) 1 0 1 :=
    Tick.full d3x0 (by decide) f17 f18
      (law9 2 0 1 (by decide))
  have d51x0 : Tick F (51,0) 1 0 2 :=
    Tick.side d17x0
      (h.tested (1,0) (17,0) (51,0) 18 rfl (by decide) (by decide))
  have d51x1 : Tick F (51,0) 1 1 27 :=
    Twine.gate_at d19x1
      d51x0 (by decide) f19 f51
      (h.paired (19,0) (51,0) 59 rfl) (by decide)
  have d53x1 : Tick F (53,0) 1 1 28 :=
    Tick.side d51x1
      (h.tested (1,1) (51,0) (53,0) 19 rfl (by decide) (by decide))
  have d53x2 : Tick F (53,0) 1 2 93 :=
    Twine.gate_at d13x2
      d53x1 (by decide) f13 f53
      (h.paired (13,0) (53,0) 55 rfl) (by decide)
  have d38x2 : Tick F (38,0) 1 2 94 :=
    Tick.side d53x2
      (h.tested (1,0) (53,0) (38,0) 22 rfl (by decide) (by decide))
  have d37x2 : Tick F (37,0) 0 2 191 :=
    Twine.part_at d38x2
      d5x2 (by decide)
      f5 f37
      (h.tested (38,0) (5,0) (37,0) 90 rfl (by decide) (by decide))
      (by decide)
  have d37x1 : Tick F (37,0) 0 1 196 :=
    Twine.gate_at d18x1
      d37x2 (by decide) f18 f37
      (h.paired (18,0) (37,0) 89 rfl) (by decide)
  have d37x3 : Tick F (37,0) 0 3 192 :=
    Twine.gate_at d18x3
      d37x0 (by decide) f18 f37
      (h.paired (18,0) (37,0) 89 rfl) (by decide)
  have d38x1 : Tick F (38,0) 1 1 97 :=
    Twine.gate_at d5x1
      d38x2 (by decide) f5 f38
      (h.paired (5,0) (38,0) 90 rfl) (by decide)
  have d38x3 : Tick F (38,0) 1 3 95 :=
    Twine.gate_at d5x3
      d38x0 (by decide) f5 f38
      (h.paired (5,0) (38,0) 90 rfl) (by decide)
  have a5t1 := collect (i := 2) (j := 1) (by decide)
    (Tick.raise (f := 199) d5x0 (by decide))
    (Tick.raise (f := 199) d5x1 (by decide))
    (Tick.raise (f := 199) d5x2 (by decide))
    (Tick.raise (f := 199) d5x3 (by decide))
  have a10t1 := collect (i := 0) (j := 1) (by decide)
    (Tick.raise (f := 199) d10x0 (by decide))
    (Tick.raise (f := 199) d10x1 (by decide))
    (Tick.raise (f := 199) d10x2 (by decide))
    (Tick.raise (f := 199) d10x3 (by decide))
  have a3t2 := collect (i := 0) (j := 2) (by decide)
    (Tick.raise (f := 199) d3x0 (by decide))
    (Tick.raise (f := 199) d3x1 (by decide))
    (Tick.raise (f := 199) d3x2 (by decide))
    (Tick.raise (f := 199) d3x3 (by decide))
  have a14t2 := collect (i := 1) (j := 2) (by decide)
    (Tick.raise (f := 199) d14x0 (by decide))
    (Tick.raise (f := 199) d14x1 (by decide))
    (Tick.raise (f := 199) d14x2 (by decide))
    (Tick.raise (f := 199) d14x3 (by decide))
  have a19t2 := collect (i := 0) (j := 2) (by decide)
    (Tick.raise (f := 199) d19x0 (by decide))
    (Tick.raise (f := 199) d19x1 (by decide))
    (Tick.raise (f := 199) d19x2 (by decide))
    (Tick.raise (f := 199) d19x3 (by decide))
  have a4t2 := collect (i := 1) (j := 2) (by decide)
    (Tick.raise (f := 199) d4x0 (by decide))
    (Tick.raise (f := 199) d4x1 (by decide))
    (Tick.raise (f := 199) d4x2 (by decide))
    (Tick.raise (f := 199) d4x3 (by decide))
  have a21t1 := collect (i := 0) (j := 1) (by decide)
    (Tick.raise (f := 199) d21x0 (by decide))
    (Tick.raise (f := 199) d21x1 (by decide))
    (Tick.raise (f := 199) d21x2 (by decide))
    (Tick.raise (f := 199) d21x3 (by decide))
  have a3t1 := collect (i := 0) (j := 1) (by decide)
    (Tick.raise (f := 199) d3x0 (by decide))
    (Tick.raise (f := 199) d3x1 (by decide))
    (Tick.raise (f := 199) d3x2 (by decide))
    (Tick.raise (f := 199) d3x3 (by decide))
  have a38t2 := collect (i := 1) (j := 2) (by decide)
    (Tick.raise (f := 199) d38x0 (by decide))
    (Tick.raise (f := 199) d38x1 (by decide))
    (Tick.raise (f := 199) d38x2 (by decide))
    (Tick.raise (f := 199) d38x3 (by decide))
  have a37t2 := collect (i := 0) (j := 2) (by decide)
    (Tick.raise (f := 199) d37x0 (by decide))
    (Tick.raise (f := 199) d37x1 (by decide))
    (Tick.raise (f := 199) d37x2 (by decide))
    (Tick.raise (f := 199) d37x3 (by decide))
  have a16t0 := collect (i := 2) (j := 0) (by decide)
    (Tick.raise (f := 199) d16x0 (by decide))
    (Tick.raise (f := 199) d16x1 (by decide))
    (Tick.raise (f := 199) d16x2 (by decide))
    (Tick.raise (f := 199) d16x3 (by decide))
  have a37t1 := collect (i := 0) (j := 1) (by decide)
    (Tick.raise (f := 199) d37x0 (by decide))
    (Tick.raise (f := 199) d37x1 (by decide))
    (Tick.raise (f := 199) d37x2 (by decide))
    (Tick.raise (f := 199) d37x3 (by decide))
  have a18t1 := collect (i := 2) (j := 1) (by decide)
    (Tick.raise (f := 199) d18x0 (by decide))
    (Tick.raise (f := 199) d18x1 (by decide))
    (Tick.raise (f := 199) d18x2 (by decide))
    (Tick.raise (f := 199) d18x3 (by decide))
  have a32t0 := collect (i := 2) (j := 0) (by decide)
    (Tick.raise (f := 199) d32x0 (by decide))
    (Tick.raise (f := 199) d32x1 (by decide))
    (Tick.raise (f := 199) d32x2 (by decide))
    (Tick.raise (f := 199) d32x3 (by decide))
  intro w u
  simp only [needed,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a5t1
  · exact a10t1
  · exact a3t2
  · exact a14t2
  · exact a19t2
  · exact a4t2
  · exact a21t1
  · exact a3t1
  · exact a38t2
  · exact a37t2
  · exact a16t0
  · exact a37t1
  · exact a18t1
  · exact a32t0

#print axioms directions
end
end MIPStar.Connes.Phase3Wing
