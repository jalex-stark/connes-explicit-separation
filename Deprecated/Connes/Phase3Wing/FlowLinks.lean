import Deprecated.Connes.Phase3Wing.FlowHits

/-! Same Twine.Frame table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Wing.Flow
open Square Win Twine.Frame
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

def letters : Fin 20 → U d
  | 0 => s.ray 3 0 3 false
  | 1 => s.ray 5 3 2 false
  | 2 => s.ray 6 0 2 false
  | 3 => s.ray 7 3 1 false
  | 4 => s.ray 8 2 0 false
  | 5 => s.ray 28 0 3 false
  | 6 => s.ray 40 1 2 false
  | 7 => s.ray 9 3 0 false
  | 8 => s.ray 10 1 0 false
  | 9 => s.ray 12 2 0 false
  | 10 => s.ray 13 1 0 false
  | 11 => s.ray 15 2 1 false
  | 12 => s.ray 39 3 1 false
  | 13 => s.ray 17 2 1 false
  | 14 => s.ray 48 0 2 false
  | 15 => s.ray 18 2 0 false
  | 16 => s.ray 19 3 2 false
  | 17 => s.ray 21 3 0 false
  | 18 => s.ray 35 2 1 false
  | _ => s.ray 22 3 0 false

/-- The corresponding oriented mirrors. -/
def partners : Fin 20 → U k
  | 0 => s.mirror 11 0 3
  | 1 => s.mirror 8 3 2
  | 2 => s.mirror 29 0 2
  | 3 => s.mirror 31 3 1
  | 4 => s.mirror 28 2 0
  | 5 => s.mirror 15 0 3
  | 6 => s.mirror 17 1 2
  | 7 => s.mirror 17 3 0
  | 8 => s.mirror 6 1 0
  | 9 => s.mirror 25 2 0
  | 10 => s.mirror 4 1 0
  | 11 => s.mirror 13 2 1
  | 12 => s.mirror 30 3 1
  | 13 => s.mirror 12 2 1
  | 14 => s.mirror 30 0 2
  | 15 => s.mirror 22 2 0
  | 16 => s.mirror 9 3 2
  | 17 => s.mirror 20 3 0
  | 18 => s.mirror 11 2 1
  | _ => s.mirror 21 3 0

theorem r4_01 : s.Rep ε 164 4 1 0 (letters s 10) :=
  (h13_01 s).flip

theorem r6_01 : s.Rep ε 164 6 1 0 (letters s 8) :=
  (h10_01 s).flip

theorem r22_02 : s.Rep ε 2004 22 2 0 (letters s 15) :=
  (h18_02 s).flip

theorem r25_02 : s.Rep ε 164 25 2 0 (letters s 9) :=
  (h12_02 s).flip

theorem r28_02 : s.Rep ε 324 28 2 0 (letters s 4) :=
  (h8_02 s).flip

theorem r29_02 : s.Rep ε 604 29 0 2 (letters s 2) :=
  (h6_02 s)

theorem r30_02 : s.Rep ε 1904 30 0 2 (letters s 14) :=
  (h48_02 s)

theorem r21_03 : s.Rep ε 164 21 3 0 (letters s 19) :=
  (h22_03 s).flip

theorem r20_03 : s.Rep ε 1004 20 3 0 (letters s 17) :=
  (h21_03 s).flip

theorem r17_03 : s.Rep ε 164 17 3 0 (letters s 7) :=
  (h9_03 s).flip

theorem r11_03 : s.Rep ε 164 11 0 3 (letters s 0) :=
  (h3_03 s)

theorem r15_03 : s.Rep ε 1884 15 0 3 (letters s 5) :=
  (h28_03 s)

theorem r11_12 : s.Rep ε 404 11 2 1 (letters s 18) :=
  (h35_12 s).flip

theorem r12_12 : s.Rep ε 604 12 2 1 (letters s 13) :=
  (h17_12 s).flip

theorem r13_12 : s.Rep ε 164 13 2 1 (letters s 11) :=
  (h15_12 s).flip

theorem r17_12 : s.Rep ε 284 17 1 2 (letters s 6) :=
  (h40_12 s)

theorem r30_13 : s.Rep ε 804 30 3 1 (letters s 12) :=
  (h39_13 s).flip

theorem r31_13 : s.Rep ε 164 31 3 1 (letters s 3) :=
  (h7_13 s).flip

theorem r9_23 : s.Rep ε 164 9 3 2 (letters s 16) :=
  (h19_23 s).flip

theorem r8_23 : s.Rep ε 364 8 3 2 (letters s 1) :=
  (h5_23 s).flip

theorem r3_01 : s.Rep ε 692 3 1 0 (letters s 19) :=
  (r21_03 s).left (h22_03 s).flip (h22_01 s).flip
    (s.clear (z:=2) e22_13)

theorem r5_01 : s.Rep ε 692 5 1 0 (letters s 9) :=
  (r25_02 s).left (h12_02 s).flip (h12_01 s).flip
    (s.clear (z:=1) e12_12)

theorem r7_01 : s.Rep ε 752 7 0 1 (letters s 0) :=
  (r11_03 s).right (h4_03 s) (h4_01 s)
    (s.clear (z:=2) e4_13)

theorem r8_01 : s.Rep ε 3420 8 0 1 (letters s 1) :=
  (r8_23 s).both (h5_23 s).flip (h5_01 s)
    (s.clear (z:=1) e5_03.flip) (s.clear (z:=1) e5_12)

theorem r9_01 : s.Rep ε 1820 9 0 1 (letters s 16) :=
  (r9_23 s).both (h19_23 s).flip (h19_01 s)
    (s.clear (z:=1) e19_03.flip) (s.clear (z:=1) e19_12)

theorem r23_02 : s.Rep ε 752 23 2 0 (letters s 11) :=
  (r13_12 s).right (h16_12 s).flip (h16_02 s).flip
    (s.clear (z:=0) e16_01)

theorem r24_02 : s.Rep ε 752 24 2 0 (letters s 10) :=
  (r4_01 s).left (h13_01 s).flip (h13_02 s).flip
    (s.clear (z:=1) e13_12.flip)

theorem r26_02 : s.Rep ε 692 26 2 0 (letters s 8) :=
  (r6_01 s).left (h10_01 s).flip (h10_02 s).flip
    (s.clear (z:=1) e10_12.flip)

theorem r27_02 : s.Rep ε 752 27 2 0 (letters s 7) :=
  (r17_03 s).left (h9_03 s).flip (h9_02 s).flip
    (s.clear (z:=0) e9_23)

theorem r19_03 : s.Rep ε 752 19 3 0 (letters s 16) :=
  (r9_23 s).right (h20_23 s).flip (h20_03 s).flip
    (s.clear (z:=2) e20_02)

theorem r18_03 : s.Rep ε 692 18 3 0 (letters s 8) :=
  (r6_01 s).left (h11_01 s).flip (h11_03 s).flip
    (s.clear (z:=2) e11_13.flip)

theorem r16_03 : s.Rep ε 1232 16 3 0 (letters s 4) :=
  (r28_02 s).left (h23_02 s).flip (h23_03 s).flip
    (s.clear (z:=0) e23_23.flip)

theorem r14_03 : s.Rep ε 752 14 3 0 (letters s 3) :=
  (r31_13 s).right (h7_13 s).flip (h7_03 s).flip
    (s.clear (z:=0) e7_01)

theorem r13_03 : s.Rep ε 1820 13 0 3 (letters s 11) :=
  (r13_12 s).both (h15_12 s).flip (h15_03 s)
    (s.clear (z:=2) e15_02.flip) (s.clear (z:=2) e15_13.flip)

theorem r12_03 : s.Rep ε 5340 12 0 3 (letters s 13) :=
  (r12_12 s).both (h17_12 s).flip (h17_03 s)
    (s.clear (z:=2) e17_02.flip) (s.clear (z:=2) e17_13.flip)

theorem r14_12 : s.Rep ε 752 14 2 1 (letters s 3) :=
  (r31_13 s).left (h7_13 s).flip (h7_12 s).flip
    (s.clear (z:=0) e7_23)

theorem r15_12 : s.Rep ε 1820 15 1 2 (letters s 0) :=
  (r11_03 s).both (h3_03 s) (h3_12 s)
    (s.clear (z:=0) e3_01) (s.clear (z:=0) e3_23)

theorem r18_12 : s.Rep ε 692 18 1 2 (letters s 8) :=
  (r6_01 s).right (h11_01 s).flip (h11_12 s)
    (s.clear (z:=2) e11_02.flip)

theorem r19_12 : s.Rep ε 752 19 1 2 (letters s 16) :=
  (r9_23 s).left (h20_23 s).flip (h20_12 s)
    (s.clear (z:=2) e20_13)

theorem r20_12 : s.Rep ε 8540 20 1 2 (letters s 17) :=
  (r20_03 s).both (h21_03 s).flip (h21_12 s)
    (s.clear (z:=2) e21_13.flip) (s.clear (z:=2) e21_02.flip)

theorem r21_12 : s.Rep ε 1220 21 1 2 (letters s 19) :=
  (r21_03 s).both (h22_03 s).flip (h22_12 s)
    (s.clear (z:=2) e22_13.flip) (s.clear (z:=2) e22_02.flip)

theorem r23_13 : s.Rep ε 752 23 3 1 (letters s 11) :=
  (r13_12 s).left (h16_12 s).flip (h16_13 s).flip
    (s.clear (z:=0) e16_23.flip)

theorem r27_13 : s.Rep ε 752 27 3 1 (letters s 7) :=
  (r17_03 s).right (h9_03 s).flip (h9_13 s).flip
    (s.clear (z:=0) e9_01.flip)

theorem r29_13 : s.Rep ε 5340 29 3 1 (letters s 2) :=
  (r29_02 s).both (h6_02 s) (h6_13 s).flip
    (s.clear (z:=1) e6_03) (s.clear (z:=1) e6_12)

theorem r28_13 : s.Rep ε 2320 28 1 3 (letters s 4) :=
  (r28_02 s).both (h8_02 s).flip (h8_13 s)
    (s.clear (z:=1) e8_12.flip) (s.clear (z:=1) e8_03.flip)

theorem r26_13 : s.Rep ε 692 26 1 3 (letters s 8) :=
  (r6_01 s).right (h10_01 s).flip (h10_13 s)
    (s.clear (z:=1) e10_03.flip)

theorem r25_13 : s.Rep ε 1220 25 1 3 (letters s 9) :=
  (r25_02 s).both (h12_02 s).flip (h12_13 s)
    (s.clear (z:=1) e12_12.flip) (s.clear (z:=1) e12_03.flip)

theorem r24_13 : s.Rep ε 752 24 1 3 (letters s 10) :=
  (r4_01 s).right (h13_01 s).flip (h13_13 s)
    (s.clear (z:=1) e13_03.flip)

theorem r22_13 : s.Rep ε 16540 22 1 3 (letters s 15) :=
  (r22_02 s).both (h18_02 s).flip (h18_13 s)
    (s.clear (z:=1) e18_12.flip) (s.clear (z:=1) e18_03.flip)

theorem r3_23 : s.Rep ε 692 3 3 2 (letters s 19) :=
  (r21_03 s).right (h22_03 s).flip (h22_23 s).flip
    (s.clear (z:=2) e22_02.flip)

theorem r4_23 : s.Rep ε 1820 4 3 2 (letters s 10) :=
  (r4_01 s).both (h14_01 s).flip (h14_23 s).flip
    (s.clear (z:=2) e14_13) (s.clear (z:=2) e14_02.flip)

theorem r10_23 : s.Rep ε 1220 10 3 2 (letters s 8) :=
  (r6_01 s).both (h11_01 s).flip (h11_23 s).flip
    (s.clear (z:=2) e11_13) (s.clear (z:=2) e11_02.flip)

theorem r7_23 : s.Rep ε 752 7 2 3 (letters s 0) :=
  (r11_03 s).left (h4_03 s) (h4_23 s)
    (s.clear (z:=2) e4_02.flip)

theorem r6_23 : s.Rep ε 1220 6 2 3 (letters s 8) :=
  (r6_01 s).both (h10_01 s).flip (h10_23 s)
    (s.clear (z:=1) e10_12) (s.clear (z:=1) e10_03.flip)

theorem r5_23 : s.Rep ε 692 5 2 3 (letters s 9) :=
  (r25_02 s).right (h12_02 s).flip (h12_23 s)
    (s.clear (z:=1) e12_03.flip)

theorem r16_12 : s.Rep ε 3428 16 1 2 (letters s 4) :=
  (r28_13 s).right (h23_13 s) (h23_12 s)
    (s.clear (z:=0) e23_23)

def charge (ε : ℝ) := ((2004:ℕ):ℝ)*ε

theorem charge_pos (s : Attempt table T ε) : 0 ≤ charge ε := mul_nonneg (Nat.cast_nonneg _) s.pos

theorem mirror_all : ∀ i, Step (((2004:ℕ):ℝ)*ε) s.Z s.Z (letters s i) (partners s i) := by
  intro i
  fin_cases i
  · exact Step.mono ((h3_03 s)) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h5_23 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h6_02 s)) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h7_13 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h8_02 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h28_03 s)) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h40_12 s)) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h9_03 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h10_01 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h12_02 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h13_01 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h15_12 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h39_13 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h17_12 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h48_02 s)) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h18_02 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h19_23 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h21_03 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h35_12 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono ((h22_03 s).flip) (mul_le_mul_of_nonneg_right (by norm_num) s.pos)

end
end MIPStar.Connes.Phase3Wing.Flow
