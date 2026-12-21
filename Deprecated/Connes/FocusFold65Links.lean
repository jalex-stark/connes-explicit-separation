import Deprecated.Connes.FocusFold65Hits

/-! FOCUS §4. Links of Fold65 with the stronger error estimate.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Fold65.Fine
open Square Win Crown
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

def letters : Fin 27 → U d
  | 0 => s.ray 3 0 1 false
  | 1 => s.ray 4 0 2 false
  | 2 => s.ray 6 1 0 false
  | 3 => s.ray 7 0 3 false
  | 4 => s.ray 9 2 0 false
  | 5 => s.ray 10 2 0 false
  | 6 => s.ray 23 0 3 false
  | 7 => s.ray 11 1 0 false
  | 8 => s.ray 12 3 2 false
  | 9 => s.ray 13 1 3 false
  | 10 => s.ray 14 0 1 false
  | 11 => s.ray 48 3 1 false
  | 12 => s.ray 15 0 2 false
  | 13 => s.ray 16 0 2 false
  | 14 => s.ray 57 2 3 false
  | 15 => s.ray 17 3 2 false
  | 16 => s.ray 18 3 1 false
  | 17 => s.ray 56 2 1 false
  | 18 => s.ray 19 2 0 false
  | 19 => s.ray 20 0 1 false
  | 20 => s.ray 21 2 3 false
  | 21 => s.ray 40 2 1 false
  | 22 => s.ray 44 1 0 false
  | 23 => s.ray 46 2 0 false
  | 24 => s.ray 48 0 1 false
  | 25 => s.ray 60 1 3 false
  | _ => s.ray 58 2 1 false

/-- The corresponding oriented mirrors. -/
def partners : Fin 27 → U k
  | 0 => s.mirror 10 0 1
  | 1 => s.mirror 39 0 2
  | 2 => s.mirror 8 1 0
  | 3 => s.mirror 26 0 3
  | 4 => s.mirror 37 2 0
  | 5 => s.mirror 36 2 0
  | 6 => s.mirror 18 0 3
  | 7 => s.mirror 7 1 0
  | 8 => s.mirror 4 3 2
  | 9 => s.mirror 42 1 3
  | 10 => s.mirror 13 0 1
  | 11 => s.mirror 41 3 1
  | 12 => s.mirror 42 0 2
  | 13 => s.mirror 43 0 2
  | 14 => s.mirror 3 2 3
  | 15 => s.mirror 7 3 2
  | 16 => s.mirror 35 3 1
  | 17 => s.mirror 21 2 1
  | 18 => s.mirror 35 2 0
  | 19 => s.mirror 15 0 1
  | 20 => s.mirror 16 2 3
  | 21 => s.mirror 20 2 1
  | 22 => s.mirror 4 1 0
  | 23 => s.mirror 33 2 0
  | 24 => s.mirror 17 0 1
  | 25 => s.mirror 44 1 3
  | _ => s.mirror 18 2 1

theorem r4_01 : s.Rep ε 224 4 1 0 (letters s 22) :=
  (h44_01 s).flip

theorem r7_01 : s.Rep ε 164 7 1 0 (letters s 7) :=
  (h11_01 s).flip

theorem r8_01 : s.Rep ε 164 8 1 0 (letters s 2) :=
  (h6_01 s).flip

theorem r10_01 : s.Rep ε 164 10 0 1 (letters s 0) :=
  (h3_01 s)

theorem r13_01 : s.Rep ε 164 13 0 1 (letters s 10) :=
  (h14_01 s)

theorem r15_01 : s.Rep ε 224 15 0 1 (letters s 19) :=
  (h20_01 s)

theorem r17_01 : s.Rep ε 464 17 0 1 (letters s 24) :=
  (h48_01 s)

theorem r33_02 : s.Rep ε 284 33 2 0 (letters s 23) :=
  (h46_02 s).flip

theorem r35_02 : s.Rep ε 164 35 2 0 (letters s 18) :=
  (h19_02 s).flip

theorem r36_02 : s.Rep ε 164 36 2 0 (letters s 5) :=
  (h10_02 s).flip

theorem r37_02 : s.Rep ε 164 37 2 0 (letters s 4) :=
  (h9_02 s).flip

theorem r39_02 : s.Rep ε 164 39 0 2 (letters s 1) :=
  (h4_02 s)

theorem r42_02 : s.Rep ε 164 42 0 2 (letters s 12) :=
  (h15_02 s)

theorem r43_02 : s.Rep ε 164 43 0 2 (letters s 13) :=
  (h16_02 s)

theorem r26_03 : s.Rep ε 164 26 0 3 (letters s 3) :=
  (h7_03 s)

theorem r18_03 : s.Rep ε 164 18 0 3 (letters s 6) :=
  (h23_03 s)

theorem r18_12 : s.Rep ε 324 18 2 1 (letters s 26) :=
  (h58_12 s).flip

theorem r20_12 : s.Rep ε 284 20 2 1 (letters s 21) :=
  (h40_12 s).flip

theorem r21_12 : s.Rep ε 484 21 2 1 (letters s 17) :=
  (h56_12 s).flip

theorem r35_13 : s.Rep ε 164 35 3 1 (letters s 16) :=
  (h18_13 s).flip

theorem r41_13 : s.Rep ε 284 41 3 1 (letters s 11) :=
  (h48_13 s).flip

theorem r42_13 : s.Rep ε 164 42 1 3 (letters s 9) :=
  (h13_13 s)

theorem r44_13 : s.Rep ε 284 44 1 3 (letters s 25) :=
  (h60_13 s)

theorem r7_23 : s.Rep ε 164 7 3 2 (letters s 15) :=
  (h17_23 s).flip

theorem r4_23 : s.Rep ε 164 4 3 2 (letters s 8) :=
  (h12_23 s).flip

theorem r3_23 : s.Rep ε 464 3 2 3 (letters s 14) :=
  (h57_23 s)

theorem r16_23 : s.Rep ε 164 16 2 3 (letters s 20) :=
  (h21_23 s)

theorem r3_01 : s.Rep ε 1112 3 1 0 (letters s 25) :=
  (r44_13 s).right (h60_13 s) (h60_01 s).flip
    (s.clear (z := 1) e60_03)

theorem r5_01 : s.Rep ε 752 5 1 0 (letters s 18) :=
  (r35_02 s).left (h19_02 s).flip (h19_01 s).flip
    (s.clear (z := 1) e19_12)

theorem r6_01 : s.Rep ε 752 6 1 0 (letters s 9) :=
  (r42_13 s).right (h13_13 s) (h13_01 s).flip
    (s.clear (z := 1) e13_03)

theorem r11_01 : s.Rep ε 692 11 0 1 (letters s 3) :=
  (r26_03 s).right (h8_03 s) (h8_01 s)
    (s.clear (z := 2) e8_13)

theorem r12_01 : s.Rep ε 752 12 0 1 (letters s 6) :=
  (r18_03 s).right (h23_03 s) (h23_01 s)
    (s.clear (z := 2) e23_13)

theorem r14_01 : s.Rep ε 752 14 0 1 (letters s 13) :=
  (r43_02 s).right (h16_02 s) (h16_01 s)
    (s.clear (z := 1) e16_12)

theorem r16_01 : s.Rep ε 1400 16 0 1 (letters s 20) :=
  (r16_23 s).both (h21_23 s) (h21_01 s)
    (s.clear (z := 2) e21_02.flip)
    (s.clear (z := 2) e21_13)

theorem r34_02 : s.Rep ε 752 34 2 0 (letters s 20) :=
  (r16_23 s).right (h22_23 s) (h22_02 s).flip
    (s.clear (z := 1) e22_03)

theorem r38_02 : s.Rep ε 692 38 2 0 (letters s 2) :=
  (r8_01 s).left (h6_01 s).flip (h6_02 s).flip
    (s.clear (z := 1) e6_12.flip)

theorem r40_02 : s.Rep ε 752 40 0 2 (letters s 3) :=
  (r26_03 s).right (h7_03 s) (h7_02 s)
    (s.clear (z := 0) e7_23)

theorem r41_02 : s.Rep ε 752 41 0 2 (letters s 8) :=
  (r4_23 s).left (h12_23 s).flip (h12_02 s)
    (s.clear (z := 1) e12_03)

theorem r44_02 : s.Rep ε 872 44 0 2 (letters s 19) :=
  (r15_01 s).right (h34_01 s) (h34_02 s)
    (s.clear (z := 1) e34_12.flip)

theorem r30_03 : s.Rep ε 872 30 3 0 (letters s 22) :=
  (r4_01 s).left (h44_01 s).flip (h44_03 s).flip
    (s.clear (z := 2) e44_13.flip)

theorem r22_03 : s.Rep ε 752 22 3 0 (letters s 16) :=
  (r35_13 s).right (h18_13 s).flip (h18_03 s).flip
    (s.clear (z := 0) e18_01)

theorem r21_03 : s.Rep ε 752 21 3 0 (letters s 15) :=
  (r7_23 s).right (h17_23 s).flip (h17_03 s).flip
    (s.clear (z := 2) e17_02)

theorem r29_03 : s.Rep ε 752 29 3 0 (letters s 7) :=
  (r7_01 s).left (h11_01 s).flip (h11_03 s).flip
    (s.clear (z := 2) e11_13.flip)

theorem r24_03 : s.Rep ε 692 24 3 0 (letters s 5) :=
  (r36_02 s).left (h10_02 s).flip (h10_03 s).flip
    (s.clear (z := 0) e10_23.flip)

theorem r25_03 : s.Rep ε 692 25 3 0 (letters s 4) :=
  (r37_02 s).left (h9_02 s).flip (h9_03 s).flip
    (s.clear (z := 0) e9_23.flip)

theorem r27_03 : s.Rep ε 752 27 0 3 (letters s 0) :=
  (r10_01 s).right (h40_01 s) (h40_03 s)
    (s.clear (z := 2) e40_13.flip)

theorem r28_03 : s.Rep ε 692 28 0 3 (letters s 1) :=
  (r39_02 s).right (h4_02 s) (h4_03 s)
    (s.clear (z := 0) e4_23.flip)

theorem r23_03 : s.Rep ε 752 23 0 3 (letters s 10) :=
  (r13_01 s).right (h14_01 s) (h14_03 s)
    (s.clear (z := 2) e14_13.flip)

theorem r31_03 : s.Rep ε 752 31 0 3 (letters s 12) :=
  (r42_02 s).right (h15_02 s) (h15_03 s)
    (s.clear (z := 0) e15_23.flip)

theorem r20_03 : s.Rep ε 812 20 0 3 (letters s 19) :=
  (r15_01 s).right (h20_01 s) (h20_03 s)
    (s.clear (z := 2) e20_13.flip)

theorem r32_03 : s.Rep ε 692 32 0 3 (letters s 20) :=
  (r16_23 s).left (h21_23 s) (h21_03 s)
    (s.clear (z := 2) e21_02)

theorem r19_12 : s.Rep ε 1052 19 2 1 (letters s 23) :=
  (r33_02 s).right (h46_02 s).flip (h46_12 s).flip
    (s.clear (z := 0) e46_01.flip)

theorem r22_12 : s.Rep ε 752 22 2 1 (letters s 16) :=
  (r35_13 s).left (h18_13 s).flip (h18_12 s).flip
    (s.clear (z := 0) e18_23)

theorem r23_12 : s.Rep ε 752 23 2 1 (letters s 10) :=
  (r13_01 s).left (h14_01 s) (h14_12 s).flip
    (s.clear (z := 2) e14_02.flip)

theorem r24_12 : s.Rep ε 692 24 2 1 (letters s 5) :=
  (r36_02 s).right (h10_02 s).flip (h10_12 s).flip
    (s.clear (z := 0) e10_01.flip)

theorem r25_12 : s.Rep ε 692 25 2 1 (letters s 4) :=
  (r37_02 s).right (h9_02 s).flip (h9_12 s).flip
    (s.clear (z := 0) e9_01.flip)

theorem r26_12 : s.Rep ε 1220 26 2 1 (letters s 3) :=
  (r26_03 s).both (h8_03 s) (h8_12 s).flip
    (s.clear (z := 2) e8_02)
    (s.clear (z := 2) e8_13)

theorem r28_12 : s.Rep ε 692 28 1 2 (letters s 1) :=
  (r39_02 s).left (h4_02 s) (h4_12 s)
    (s.clear (z := 0) e4_01.flip)

theorem r29_12 : s.Rep ε 752 29 1 2 (letters s 7) :=
  (r7_01 s).right (h11_01 s).flip (h11_12 s)
    (s.clear (z := 2) e11_02.flip)

theorem r30_12 : s.Rep ε 752 30 1 2 (letters s 8) :=
  (r4_23 s).left (h44_23 s).flip (h44_12 s)
    (s.clear (z := 2) e44_13)

theorem r31_12 : s.Rep ε 752 31 1 2 (letters s 12) :=
  (r42_02 s).left (h15_02 s) (h15_12 s)
    (s.clear (z := 0) e15_01.flip)

theorem r32_12 : s.Rep ε 752 32 1 2 (letters s 15) :=
  (r7_23 s).left (h17_23 s).flip (h17_12 s)
    (s.clear (z := 2) e17_13)

theorem r33_13 : s.Rep ε 752 33 3 1 (letters s 8) :=
  (r4_23 s).right (h12_23 s).flip (h12_13 s).flip
    (s.clear (z := 1) e12_12)

theorem r36_13 : s.Rep ε 1220 36 3 1 (letters s 5) :=
  (r36_02 s).both (h10_02 s).flip (h10_13 s).flip
    (s.clear (z := 0) e10_23)
    (s.clear (z := 0) e10_01.flip)

theorem r43_13 : s.Rep ε 1220 43 3 1 (letters s 4) :=
  (r37_02 s).both (h9_02 s).flip (h9_13 s).flip
    (s.clear (z := 0) e9_23)
    (s.clear (z := 0) e9_01.flip)

theorem r39_13 : s.Rep ε 1400 39 3 1 (letters s 1) :=
  (r39_02 s).both (h5_02 s) (h5_13 s).flip
    (s.clear (z := 1) e5_03)
    (s.clear (z := 1) e5_12)

theorem r37_13 : s.Rep ε 692 37 3 1 (letters s 0) :=
  (r10_01 s).left (h3_01 s) (h3_13 s).flip
    (s.clear (z := 1) e3_03.flip)

theorem r38_13 : s.Rep ε 692 38 1 3 (letters s 2) :=
  (r8_01 s).right (h6_01 s).flip (h6_13 s)
    (s.clear (z := 1) e6_03.flip)

theorem r40_13 : s.Rep ε 752 40 1 3 (letters s 3) :=
  (r26_03 s).left (h7_03 s) (h7_13 s)
    (s.clear (z := 0) e7_01.flip)

theorem r34_13 : s.Rep ε 752 34 1 3 (letters s 20) :=
  (r16_23 s).left (h22_23 s) (h22_13 s)
    (s.clear (z := 1) e22_12)

theorem r14_23 : s.Rep ε 752 14 3 2 (letters s 13) :=
  (r43_02 s).left (h16_02 s) (h16_23 s).flip
    (s.clear (z := 1) e16_03.flip)

theorem r17_23 : s.Rep ε 1112 17 3 2 (letters s 11) :=
  (r41_13 s).right (h48_13 s).flip (h48_23 s).flip
    (s.clear (z := 1) e48_12.flip)

theorem r13_23 : s.Rep ε 692 13 3 2 (letters s 1) :=
  (r39_02 s).left (h5_02 s) (h5_23 s).flip
    (s.clear (z := 1) e5_03.flip)

theorem r10_23 : s.Rep ε 1220 10 3 2 (letters s 0) :=
  (r10_01 s).both (h3_01 s) (h3_23 s).flip
    (s.clear (z := 1) e3_03)
    (s.clear (z := 1) e3_12.flip)

theorem r8_23 : s.Rep ε 1220 8 2 3 (letters s 2) :=
  (r8_01 s).both (h6_01 s).flip (h6_23 s)
    (s.clear (z := 1) e6_12)
    (s.clear (z := 1) e6_03.flip)

theorem r11_23 : s.Rep ε 692 11 2 3 (letters s 3) :=
  (r26_03 s).left (h8_03 s) (h8_23 s)
    (s.clear (z := 2) e8_02.flip)

theorem r12_23 : s.Rep ε 752 12 2 3 (letters s 6) :=
  (r18_03 s).left (h58_03 s) (h58_23 s)
    (s.clear (z := 2) e58_02.flip)

theorem r6_23 : s.Rep ε 752 6 2 3 (letters s 9) :=
  (r42_13 s).left (h13_13 s) (h13_23 s)
    (s.clear (z := 1) e13_12.flip)

theorem r5_23 : s.Rep ε 752 5 2 3 (letters s 18) :=
  (r35_02 s).right (h19_02 s).flip (h19_23 s)
    (s.clear (z := 1) e19_03.flip)

theorem r15_23 : s.Rep ε 1520 15 2 3 (letters s 19) :=
  (r15_01 s).both (h20_01 s) (h20_23 s)
    (s.clear (z := 2) e20_02)
    (s.clear (z := 2) e20_13.flip)

theorem r9_01 : s.Rep ε 1280 9 1 0 (letters s 1) :=
  (r28_12 s).right (h36_12 s) (h36_01 s).flip
    (s.clear (z := 2) e36_02)

theorem r19_03 : s.Rep ε 1460 19 3 0 (letters s 8) :=
  (r33_13 s).right (h46_13 s).flip (h46_03 s).flip
    (s.clear (z := 0) e46_01)

theorem r27_12 : s.Rep ε 1808 27 1 2 (letters s 0) :=
  (r10_23 s).left (h23_23 s).flip (h23_12 s)
    (s.clear (z := 2) e23_13)

theorem r9_23 : s.Rep ε 1280 9 2 3 (letters s 1) :=
  (r28_03 s).left (h36_03 s) (h36_23 s)
    (s.clear (z := 2) e36_02.flip)

theorem mirror_all : ∀ i, Step (512*ε) s.Z s.Z (letters s i) (partners s i) := by
  intro i
  fin_cases i
  · exact Step.mono (h3_01 s)
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h4_02 s)
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h6_01 s).flip
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h7_03 s)
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h9_02 s).flip
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h10_02 s).flip
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h23_03 s)
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h11_01 s).flip
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h12_23 s).flip
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h13_13 s)
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h14_01 s)
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h48_13 s).flip
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h15_02 s)
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h16_02 s)
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h57_23 s)
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h17_23 s).flip
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h18_13 s).flip
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h56_12 s).flip
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h19_02 s).flip
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h20_01 s)
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h21_23 s)
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h40_12 s).flip
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h44_01 s).flip
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h46_02 s).flip
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h48_01 s)
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h60_13 s)
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)
  · exact Step.mono (h58_12 s).flip
      (mul_le_mul_of_nonneg_right (by norm_num) s.pos)

end
end MIPStar.Connes.Fold65.Fine
