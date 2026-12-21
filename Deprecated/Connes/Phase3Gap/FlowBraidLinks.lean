import Deprecated.Connes.Phase3Gap.FlowBraidHits

/-! Same Braid.Frame table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.FlowBraid
open Square Win Braid.Frame
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

def letters : Fin 20 → U d
  | 0 => s.ray 3 1 0 false
  | 1 => s.ray 5 2 1 false
  | 2 => s.ray 7 0 1 false
  | 3 => s.ray 8 3 1 false
  | 4 => s.ray 9 2 0 false
  | 5 => s.ray 10 2 0 false
  | 6 => s.ray 11 3 1 false
  | 7 => s.ray 12 1 2 false
  | 8 => s.ray 13 0 3 false
  | 9 => s.ray 14 1 0 false
  | 10 => s.ray 15 1 0 false
  | 11 => s.ray 16 2 0 false
  | 12 => s.ray 37 3 1 false
  | 13 => s.ray 17 3 1 false
  | 14 => s.ray 46 0 2 false
  | 15 => s.ray 18 3 2 false
  | 16 => s.ray 19 2 0 false
  | 17 => s.ray 21 1 0 false
  | 18 => s.ray 33 1 3 false
  | _ => s.ray 41 0 2 false

/-- The corresponding oriented mirrors. -/
def partners : Fin 20 → U k
  | 0 => s.mirror 8 1 0
  | 1 => s.mirror 17 2 1
  | 2 => s.mirror 10 0 1
  | 3 => s.mirror 27 3 1
  | 4 => s.mirror 26 2 0
  | 5 => s.mirror 25 2 0
  | 6 => s.mirror 30 3 1
  | 7 => s.mirror 18 1 2
  | 8 => s.mirror 14 0 3
  | 9 => s.mirror 6 1 0
  | 10 => s.mirror 5 1 0
  | 11 => s.mirror 23 2 0
  | 12 => s.mirror 29 3 1
  | 13 => s.mirror 22 3 1
  | 14 => s.mirror 29 0 2
  | 15 => s.mirror 12 3 2
  | 16 => s.mirror 21 2 0
  | 17 => s.mirror 3 1 0
  | 18 => s.mirror 25 1 3
  | _ => s.mirror 30 0 2

theorem r3_01 : s.Rep ε 1004 3 1 0 (letters s 17) :=
  (h21_01 s).flip

theorem r5_01 : s.Rep ε 164 5 1 0 (letters s 10) :=
  (h15_01 s).flip

theorem r6_01 : s.Rep ε 1644 6 1 0 (letters s 9) :=
  (h14_01 s).flip

theorem r8_01 : s.Rep ε 164 8 1 0 (letters s 0) :=
  (h3_01 s).flip

theorem r10_01 : s.Rep ε 164 10 0 1 (letters s 2) :=
  (h7_01 s)

theorem r21_02 : s.Rep ε 164 21 2 0 (letters s 16) :=
  (h19_02 s).flip

theorem r23_02 : s.Rep ε 164 23 2 0 (letters s 11) :=
  (h16_02 s).flip

theorem r25_02 : s.Rep ε 164 25 2 0 (letters s 5) :=
  (h10_02 s).flip

theorem r26_02 : s.Rep ε 164 26 2 0 (letters s 4) :=
  (h9_02 s).flip

theorem r29_02 : s.Rep ε 1124 29 0 2 (letters s 14) :=
  (h46_02 s)

theorem r30_02 : s.Rep ε 404 30 0 2 (letters s 19) :=
  (h41_02 s)

theorem r14_03 : s.Rep ε 284 14 0 3 (letters s 8) :=
  (h13_03 s)

theorem r17_12 : s.Rep ε 164 17 2 1 (letters s 1) :=
  (h5_12 s).flip

theorem r18_12 : s.Rep ε 564 18 1 2 (letters s 7) :=
  (h12_12 s)

theorem r22_13 : s.Rep ε 484 22 3 1 (letters s 13) :=
  (h17_13 s).flip

theorem r29_13 : s.Rep ε 484 29 3 1 (letters s 12) :=
  (h37_13 s).flip

theorem r30_13 : s.Rep ε 164 30 3 1 (letters s 6) :=
  (h11_13 s).flip

theorem r27_13 : s.Rep ε 484 27 3 1 (letters s 3) :=
  (h8_13 s).flip

theorem r25_13 : s.Rep ε 284 25 1 3 (letters s 18) :=
  (h33_13 s)

theorem r12_23 : s.Rep ε 164 12 3 2 (letters s 15) :=
  (h18_23 s).flip

theorem r4_01 : s.Rep ε 752 4 1 0 (letters s 11) :=
  (r23_02 s).left (h16_02 s).flip (h16_01 s).flip
    (s.clear (z:=1) e16_12)

theorem r7_01 : s.Rep ε 752 7 1 0 (letters s 5) :=
  (r25_02 s).left (h10_02 s).flip (h10_01 s).flip
    (s.clear (z:=1) e10_12)

theorem r9_01 : s.Rep ε 752 9 0 1 (letters s 1) :=
  (r17_12 s).left (h5_12 s).flip (h5_01 s)
    (s.clear (z:=2) e5_02)

theorem r11_01 : s.Rep ε 752 11 0 1 (letters s 6) :=
  (r30_13 s).left (h11_13 s).flip (h11_01 s)
    (s.clear (z:=1) e11_03)

theorem r22_02 : s.Rep ε 4380 22 2 0 (letters s 13) :=
  (r22_13 s).both (h17_13 s).flip (h17_02 s).flip
    (s.clear (z:=0) e17_23.flip) (s.clear (z:=0) e17_01)

theorem r27_02 : s.Rep ε 3180 27 2 0 (letters s 3) :=
  (r27_13 s).both (h8_13 s).flip (h8_02 s).flip
    (s.clear (z:=0) e8_23.flip) (s.clear (z:=0) e8_01)

theorem r28_02 : s.Rep ε 752 28 2 0 (letters s 0) :=
  (r8_01 s).left (h3_01 s).flip (h3_02 s).flip
    (s.clear (z:=1) e3_12.flip)

theorem r13_03 : s.Rep ε 692 13 3 0 (letters s 16) :=
  (r21_02 s).left (h20_02 s).flip (h20_03 s).flip
    (s.clear (z:=0) e20_23.flip)

theorem r20_03 : s.Rep ε 752 20 3 0 (letters s 15) :=
  (r12_23 s).right (h18_23 s).flip (h18_03 s).flip
    (s.clear (z:=2) e18_02)

theorem r19_03 : s.Rep ε 692 19 3 0 (letters s 10) :=
  (r5_01 s).left (h15_01 s).flip (h15_03 s).flip
    (s.clear (z:=2) e15_13.flip)

theorem r15_03 : s.Rep ε 692 15 3 0 (letters s 4) :=
  (r26_02 s).left (h9_02 s).flip (h9_03 s).flip
    (s.clear (z:=0) e9_23.flip)

theorem r17_03 : s.Rep ε 1820 17 3 0 (letters s 1) :=
  (r17_12 s).both (h6_12 s).flip (h6_03 s).flip
    (s.clear (z:=0) e6_23) (s.clear (z:=0) e6_01)

theorem r16_03 : s.Rep ε 692 16 0 3 (letters s 2) :=
  (r10_01 s).right (h7_01 s) (h7_03 s)
    (s.clear (z:=2) e7_13.flip)

theorem r18_03 : s.Rep ε 3280 18 0 3 (letters s 7) :=
  (r18_12 s).both (h12_12 s) (h12_03 s)
    (s.clear (z:=0) e12_01.flip) (s.clear (z:=0) e12_23.flip)

theorem r13_12 : s.Rep ε 692 13 2 1 (letters s 16) :=
  (r21_02 s).right (h20_02 s).flip (h20_12 s).flip
    (s.clear (z:=0) e20_01.flip)

theorem r14_12 : s.Rep ε 1820 14 2 1 (letters s 8) :=
  (r14_03 s).both (h13_03 s) (h13_12 s).flip
    (s.clear (z:=2) e13_02) (s.clear (z:=2) e13_13)

theorem r15_12 : s.Rep ε 692 15 2 1 (letters s 4) :=
  (r26_02 s).right (h9_02 s).flip (h9_12 s).flip
    (s.clear (z:=0) e9_01.flip)

theorem r16_12 : s.Rep ε 692 16 2 1 (letters s 2) :=
  (r10_01 s).left (h7_01 s) (h7_12 s).flip
    (s.clear (z:=2) e7_02.flip)

theorem r19_12 : s.Rep ε 692 19 1 2 (letters s 10) :=
  (r5_01 s).right (h15_01 s).flip (h15_12 s)
    (s.clear (z:=2) e15_02.flip)

theorem r20_12 : s.Rep ε 752 20 1 2 (letters s 15) :=
  (r12_23 s).left (h18_23 s).flip (h18_12 s)
    (s.clear (z:=2) e18_13)

theorem r21_13 : s.Rep ε 1220 21 3 1 (letters s 16) :=
  (r21_02 s).both (h20_02 s).flip (h20_13 s).flip
    (s.clear (z:=0) e20_23) (s.clear (z:=0) e20_01.flip)

theorem r26_13 : s.Rep ε 1220 26 3 1 (letters s 4) :=
  (r26_02 s).both (h9_02 s).flip (h9_13 s).flip
    (s.clear (z:=0) e9_23) (s.clear (z:=0) e9_01.flip)

theorem r28_13 : s.Rep ε 752 28 1 3 (letters s 0) :=
  (r8_01 s).right (h3_01 s).flip (h3_13 s)
    (s.clear (z:=1) e3_03.flip)

theorem r24_13 : s.Rep ε 1052 24 1 3 (letters s 8) :=
  (r14_03 s).left (h40_03 s) (h40_13 s)
    (s.clear (z:=0) e40_01.flip)

theorem r23_13 : s.Rep ε 1820 23 1 3 (letters s 16) :=
  (r21_02 s).both (h19_02 s).flip (h19_13 s)
    (s.clear (z:=1) e19_12.flip) (s.clear (z:=1) e19_03.flip)

theorem r3_23 : s.Rep ε 8540 3 3 2 (letters s 17) :=
  (r3_01 s).both (h21_01 s).flip (h21_23 s).flip
    (s.clear (z:=2) e21_13) (s.clear (z:=2) e21_02.flip)

theorem r5_23 : s.Rep ε 1220 5 3 2 (letters s 10) :=
  (r5_01 s).both (h15_01 s).flip (h15_23 s).flip
    (s.clear (z:=2) e15_13) (s.clear (z:=2) e15_02.flip)

theorem r6_23 : s.Rep ε 13660 6 3 2 (letters s 9) :=
  (r6_01 s).both (h14_01 s).flip (h14_23 s).flip
    (s.clear (z:=2) e14_13) (s.clear (z:=2) e14_02.flip)

theorem r11_23 : s.Rep ε 752 11 3 2 (letters s 6) :=
  (r30_13 s).right (h11_13 s).flip (h11_23 s).flip
    (s.clear (z:=1) e11_12.flip)

theorem r8_23 : s.Rep ε 1820 8 3 2 (letters s 0) :=
  (r8_01 s).both (h4_01 s).flip (h4_23 s).flip
    (s.clear (z:=2) e4_13) (s.clear (z:=2) e4_02.flip)

theorem r9_23 : s.Rep ε 752 9 2 3 (letters s 1) :=
  (r17_12 s).right (h5_12 s).flip (h5_23 s)
    (s.clear (z:=2) e5_13.flip)

theorem r10_23 : s.Rep ε 1220 10 2 3 (letters s 2) :=
  (r10_01 s).both (h7_01 s) (h7_23 s)
    (s.clear (z:=2) e7_02) (s.clear (z:=2) e7_13.flip)

theorem r7_23 : s.Rep ε 752 7 2 3 (letters s 5) :=
  (r25_02 s).right (h10_02 s).flip (h10_23 s)
    (s.clear (z:=1) e10_03.flip)

theorem r4_23 : s.Rep ε 752 4 2 3 (letters s 11) :=
  (r23_02 s).right (h16_02 s).flip (h16_23 s)
    (s.clear (z:=1) e16_03.flip)

theorem r24_02 : s.Rep ε 2588 24 2 0 (letters s 8) :=
  (r14_12 s).right (h40_12 s).flip (h40_02 s).flip
    (s.clear (z:=0) e40_01)

def charge (ε : ℝ) := ((1644:ℕ):ℝ)*ε

theorem charge_pos (s : Attempt table T ε) : 0 ≤ charge ε := mul_nonneg (Nat.cast_nonneg _) s.pos

theorem mirror_all : ∀ i, Step (((1644:ℕ):ℝ)*ε) s.Z s.Z (letters s i) (partners s i) := by
  intro i
  fin_cases i
  · exact Step.mono ((h3_01 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h5_12 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h7_01 s)) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h8_13 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h9_02 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h10_02 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h11_13 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h12_12 s)) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h13_03 s)) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h14_01 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h15_01 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h16_02 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h37_13 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h17_13 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h46_02 s)) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h18_23 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h19_02 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h21_01 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h33_13 s)) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h41_02 s)) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)

end
end MIPStar.Connes.Phase3Gap.FlowBraid
