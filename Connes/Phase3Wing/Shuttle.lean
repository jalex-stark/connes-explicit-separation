import Connes.Phase3Wing.LocalSlot
import Connes.Phase3Wing.SeedPins
import Connes.BlockWing.SpanCheck
import Connes.Taper.Combine
import Connes.Twine.Rate

/-! Carry out the mixed direction proof. The frame, cuts and all
selector addresses use the initial layer throughout. -/
namespace MIPStar.Connes.Phase3Wing.Localized
open Square Prism Matrix AltPort Trit Clip Cross Balance Foil Taper BlockWing.Span
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits 61 k} {X : Fin 98 → Obs d}
set_option maxRecDepth 65536
set_option maxHeartbeats 6200000

theorem delayed (ev : Actual scheme T X Q δ) (n : 0 ≤ δ) :
    Arc T Q 2 14 (5263912*δ) ∧ Arc T Q 0 16 (8588560*δ) ∧ Arc T Q 0 32 (3341328*δ) := by
  have a := Clip.read_raw ev
  have low := layer_zero good (straight n ev)
  obtain ⟨g,h⟩ := Layer.obtain_model good low 0 (by decide)
  have high := Balance.rung early_valid Balance.direct ev n
  obtain ⟨z,_⟩ := Layer.obtain_model early_valid high 0 (by decide)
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
  have q3 := Balance.magic_anti hm0 hm1 hm2 cv0 cv1 cv2
  have q4 := Balance.magic_anti hm0.symm hm1.symm hm2.symm cv1 cv0 cv2
  have q5 := Balance.extend_anti hm1 (h.paired (0,0) (3,0) 2 rfl) q4
  have hs : 25376*δ ≤ 35936*δ := by linarith only [g.nonneg]
  have f3 := h.keeps F (3,0) 0 2 rfl
  have f4 := h.keeps F (4,0) 1 10 rfl
  have f5 := h.keeps F (5,0) 2 24 rfl
  have f9 := h.keeps F (9,0) 1 12 rfl
  have f10 := h.keeps F (10,0) 0 7 rfl
  have f16 := h.keeps F (16,0) 2 30 rfl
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
  have f41 := h.keeps F (41,0) 1 14 rfl
  have f42 := h.keeps F (42,0) 2 30 rfl
  have f43 := h.keeps F (43,0) 1 12 rfl
  have f45 := h.keeps F (45,0) 0 7 rfl
  have f59 := h.keeps F (59,0) 2 26 rfl
  have rr12 := h.row (23,0) (4,0) (24,0) 66 67
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law12 := Row.law ![23,4,24] rr12
  have rr13 := h.row (4,0) (25,0) (26,0) 40 41
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law13 := Row.law ![4,25,26] rr13
  have rr20 := h.row (35,0) (34,0) (5,0) 82 83
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have law20 := Row.law ![35,34,5] rr20
  have y5 := Balance.extend_anti hm1.symm (h.paired (1,0) (4,0) 10 rfl)
    (Balance.magic_anti hm0 hm1 hm2 cv0 cv1 cv2)
  obtain ⟨S,sp⟩ := Tint.pivot (q:=(10,0)) (b:=(43,0)) (X:=X 46) (Y:=X 12)
    y5 (yes_proj (Q 11))
    ((a 46).tests (11,0) (by decide)) ((a 46).tests (10,0) (by decide))
    ((a 12).tests (11,0) (by decide)) ((a 12).tests (43,0) (by decide))
  obtain ⟨R,rp⟩ := Tint.pivot (q:=(10,0)) (b:=(9,0)) (X:=X 46) (Y:=X 12)
    y5 (yes_proj (Q 11))
    ((a 46).tests (11,0) (by decide)) ((a 46).tests (10,0) (by decide))
    ((a 12).tests (11,0) (by decide)) ((a 12).tests (9,0) (by decide))
  have ml (i : Fin 98) (p : Pin 61) (q : Pin 61) (e : (scheme i).key = p)
      (m : q ∈ (scheme i).tests) (u : (find p.1).stage ≤ 0) (v : (early q.1).stage ≤ 1) :
      Meet T (X i) (Clip.read (standin Q find 0 0) p) (Clip.read (standin Q early 1 0) q) δ := by
    simp only [Clip.read,standin,if_pos u,if_pos v]
    rw [← e]
    exact (a i).tests q m
  have c14 := Localized.branch g (z.left_proj (14,0)) (Clip.proj _ (14,0)) (z.agree (14,0))
    (ml 14 (1,0) (14,0) rfl (by decide) (by decide) (by decide))
    (((BlockWing.standin_raw good low 0) 14).tests (41,0) (by decide))
  have c15 := Localized.branch g (z.left_proj (15,0)) (Clip.proj _ (15,0)) (z.agree (15,0))
    (ml 31 (2,1) (15,0) rfl (by decide) (by decide) (by decide))
    (((BlockWing.standin_raw good low 0) 31).tests (42,0) (by decide))
  have c3 := Localized.both g (z.left_proj (14,0)) (Clip.proj _ (14,0))
    (z.left_proj (15,0)) (Clip.proj _ (15,0)) (z.agree (14,0)) (z.agree (15,0))
    (ml 36 (3,0) (14,0) rfl (by decide) (by decide) (by decide))
    (ml 36 (3,0) (15,0) rfl (by decide) (by decide) (by decide))
  have mc14 : Signed T δ (z.u (14,0)) :=
    ⟨_,(z.mirrored (14,0)).mono (by linarith only)⟩
  have mc15 : Signed T δ (z.u (15,0)) :=
    ⟨_,(z.mirrored (15,0)).mono (by linarith only)⟩
  have f14 : Edge F (z.u (14,0)) 1 := c14.2
  have f15 : Edge F (z.u (15,0)) 2 := sign_flipped g 2 c15.2
  have b15 : Bond T (g.u (2,1)) (z.u (15,0)) (g.u (42,0)) (310184*δ) :=
    Square.Close.symm c15.1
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
  have d26x0 : Micro.Paid F (26,0) 2 0 111968 :=
    Micro.full d4x0 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d9x2 : Micro.Paid F (9,0) 1 2 2409968 :=
    Tint.skip d5x2 d10x2 (by decide) f10 f9 rp
  have d9x3 : Micro.Paid F (9,0) 1 3 2514832 :=
    Micro.gate_at d3x3
      d9x2 (by decide) f3 f9
      (h.paired (3,0) (9,0) 37 rfl) (by decide)
  have d41x3 : Micro.Paid F (41,0) 1 3 2535312 :=
    Micro.side d9x3
      (h.tested (1,1) (9,0) (41,0) 21 rfl (by decide) (by decide))
  have d41x0 : Micro.Paid F (41,0) 1 0 2799248 :=
    Micro.gate_at d26x0
      d41x3 (by decide) f26 f41
      (h.paired (26,0) (41,0) 95 rfl) (by decide)
  have d14x0 : Goes F (z.u (14,0)) 1 0 3127864 :=
    Localized.side (P:=g.u (41,0)) (n:=2799248) d41x0 c14.1
  have d14x1 : Goes F (z.u (14,0)) 1 1 4672728 :=
    Localized.gate d3x1 d14x0 (by decide) f3 f14 mc14 c3.2 (by decide)
  have d26x2 : Micro.Paid F (26,0) 2 2 111968 :=
    Micro.full d4x2 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d9x0 : Micro.Paid F (9,0) 1 0 2579696 :=
    Tint.skip d5x0 d10x0 (by decide) f10 f9 rp
  have d9x1 : Micro.Paid F (9,0) 1 1 2684560 :=
    Micro.gate_at d3x1
      d9x0 (by decide) f3 f9
      (h.paired (3,0) (9,0) 37 rfl) (by decide)
  have d41x1 : Micro.Paid F (41,0) 1 1 2705040 :=
    Micro.side d9x1
      (h.tested (1,1) (9,0) (41,0) 21 rfl (by decide) (by decide))
  have d41x2 : Micro.Paid F (41,0) 1 2 2968976 :=
    Micro.gate_at d26x2
      d41x1 (by decide) f26 f41
      (h.paired (26,0) (41,0) 95 rfl) (by decide)
  have d14x2 : Goes F (z.u (14,0)) 1 2 3297592 :=
    Localized.side (P:=g.u (41,0)) (n:=2968976) d41x2 c14.1
  have d14x3 : Goes F (z.u (14,0)) 1 3 4842456 :=
    Localized.gate d3x3 d14x2 (by decide) f3 f14 mc14 c3.2 (by decide)
  have d25x0 : Micro.Paid F (25,0) 0 0 111968 :=
    Micro.full d4x0 (by decide) f25 f26
      (law13 2 0 1 (by decide))
  have d27x0 : Micro.Paid F (27,0) 0 0 132448 :=
    Micro.side d25x0
      (h.tested (0,0) (25,0) (27,0) 4 rfl (by decide) (by decide))
  have d15x1 : Goes F (z.u (15,0)) 2 1 7952456 :=
    Localized.part_at d3x1 d14x1 (by decide) f14 f15 mc14 mc15 c3.1 (by decide)
  have d42x1 : Micro.Paid F (42,0) 2 1 8281072 :=
    Localized.side (R:=g.u (42,0)) d15x1 b15
  have d42x0 : Micro.Paid F (42,0) 2 0 8453520 :=
    Micro.gate_at d27x0
      d42x1 (by decide) f27 f42
      (h.paired (27,0) (42,0) 75 rfl) (by decide)
  have d16x0 : Micro.Paid F (16,0) 2 0 8474000 :=
    Micro.side d42x0
      (h.tested (2,0) (42,0) (16,0) 30 rfl (by decide) (by decide))
  have d27x3 : Micro.Paid F (27,0) 0 3 302176 :=
    Micro.gate_at d5x3
      d27x0 (by decide) f5 f27
      (h.paired (5,0) (27,0) 47 rfl) (by decide)
  have d15x2 : Goes F (z.u (15,0)) 2 2 6577320 :=
    Localized.part_at d3x2 d14x2 (by decide) f14 f15 mc14 mc15 c3.1 (by decide)
  have d42x2 : Micro.Paid F (42,0) 2 2 6905936 :=
    Localized.side (R:=g.u (42,0)) d15x2 b15
  have d42x3 : Micro.Paid F (42,0) 2 3 7248112 :=
    Micro.gate_at d27x3
      d42x2 (by decide) f27 f42
      (h.paired (27,0) (42,0) 75 rfl) (by decide)
  have d16x3 : Micro.Paid F (16,0) 2 3 7268592 :=
    Micro.side d42x3
      (h.tested (2,0) (42,0) (16,0) 30 rfl (by decide) (by decide))
  have d16x1 : Micro.Paid F (16,0) 2 1 7373456 :=
    Micro.gate_at d4x1
      d16x3 (by decide) f4 f16
      (h.paired (4,0) (16,0) 57 rfl) (by decide)
  have d16x2 : Micro.Paid F (16,0) 2 2 8578864 :=
    Micro.gate_at d4x2
      d16x0 (by decide) f4 f16
      (h.paired (4,0) (16,0) 57 rfl) (by decide)
  have d26x3 : Micro.Paid F (26,0) 2 3 111968 :=
    Micro.full d4x3 (by decide) f26 f25
      (law13 1 0 2 (by decide))
  have d43x0 : Micro.Paid F (43,0) 1 0 2579696 :=
    Tint.skip d5x0 d10x0 (by decide) f10 f43 sp
  have d43x3 : Micro.Paid F (43,0) 1 3 2843632 :=
    Micro.gate_at d26x3
      d43x0 (by decide) f26 f43
      (h.paired (26,0) (43,0) 73 rfl) (by decide)
  have d31x3 : Micro.Paid F (31,0) 1 3 2864112 :=
    Micro.side d43x3
      (h.tested (1,1) (43,0) (31,0) 13 rfl (by decide) (by decide))
  have d31x0 : Micro.Paid F (31,0) 1 0 3033840 :=
    Micro.gate_at d5x0
      d31x3 (by decide) f5 f31
      (h.paired (5,0) (31,0) 44 rfl) (by decide)
  have d24x2 : Micro.Paid F (24,0) 2 2 111968 :=
    Micro.full d4x2 (by decide) f24 f23
      (law12 0 1 2 (by decide))
  have d59x2 : Micro.Paid F (59,0) 2 2 132448 :=
    Micro.side d24x2
      (h.tested (2,1) (24,0) (59,0) 27 rfl (by decide) (by decide))
  have d59x0 : Micro.Paid F (59,0) 2 0 3206288 :=
    Micro.gate_at d31x0
      d59x2 (by decide) f31 f59
      (h.paired (31,0) (59,0) 78 rfl) (by decide)
  have d32x0 : Micro.Paid F (32,0) 2 0 3226768 :=
    Micro.side d59x0
      (h.tested (2,0) (59,0) (32,0) 26 rfl (by decide) (by decide))
  have d24x1 : Micro.Paid F (24,0) 2 1 111968 :=
    Micro.full d4x1 (by decide) f24 f23
      (law12 0 1 2 (by decide))
  have d59x1 : Micro.Paid F (59,0) 2 1 132448 :=
    Micro.side d24x1
      (h.tested (2,1) (24,0) (59,0) 27 rfl (by decide) (by decide))
  have d59x3 : Micro.Paid F (59,0) 2 3 3036560 :=
    Micro.gate_at d31x3
      d59x1 (by decide) f31 f59
      (h.paired (31,0) (59,0) 78 rfl) (by decide)
  have d32x3 : Micro.Paid F (32,0) 2 3 3057040 :=
    Micro.side d59x3
      (h.tested (2,0) (59,0) (32,0) 26 rfl (by decide) (by decide))
  have d32x1 : Micro.Paid F (32,0) 2 1 3161904 :=
    Micro.gate_at d4x1
      d32x3 (by decide) f4 f32
      (h.paired (4,0) (32,0) 81 rfl) (by decide)
  have d32x2 : Micro.Paid F (32,0) 2 2 3331632 :=
    Micro.gate_at d4x2
      d32x0 (by decide) f4 f32
      (h.paired (4,0) (32,0) 81 rfl) (by decide)
  have ant14 := Localized.collect (i:=1) (j:=2) (by decide)
    (Goes.raise (t:=4842456) d14x0 (by decide))
    (Goes.raise (t:=4842456) d14x1 (by decide))
    (Goes.raise (t:=4842456) d14x2 (by decide))
    (Goes.raise (t:=4842456) d14x3 (by decide))
  have ant16 := Micro.collect (i:=2) (j:=0) (by decide)
    (Micro.raise (t:=8578864) d16x0 (by decide))
    (Micro.raise (t:=8578864) d16x1 (by decide))
    (Micro.raise (t:=8578864) d16x2 (by decide))
    (Micro.raise (t:=8578864) d16x3 (by decide))
  have ant32 := Micro.collect (i:=2) (j:=0) (by decide)
    (Micro.raise (t:=3331632) d32x0 (by decide))
    (Micro.raise (t:=3331632) d32x1 (by decide))
    (Micro.raise (t:=3331632) d32x2 (by decide))
    (Micro.raise (t:=3331632) d32x3 (by decide))
  have ax : standin Q find 0 0 2 = standin Q early 1 0 2 :=
    (show standin Q find 0 0 2 = Q 2 from if_pos (by decide)).trans (if_pos (by decide)).symm
  have s14 := Localized.lift z ax ant14
  refine ⟨?_,?_,?_⟩
  · exact Foil.arc s14 (if_pos (by decide)) (if_pos (by decide)) (by push_cast; linarith only)
  · exact Foil.arc ant16 (if_pos (by decide)) (if_pos (by decide)) (by push_cast; linarith only)
  · exact Foil.arc ant32 (if_pos (by decide)) (if_pos (by decide)) (by push_cast; linarith only)

#print axioms delayed
end
end MIPStar.Connes.Phase3Wing.Localized
