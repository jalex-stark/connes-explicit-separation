import Connes.CrestDelta
import Connes.Phase3Gap.FastFoldHits

/-! Reprice the existing Fold65 axes with their individual costs. -/
namespace MIPStar.Connes.Phase3Gap.FastFold
open Square Win Crown Fold65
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

theorem r4_01 : s.Rep ε 41 4 1 0 (letters s 22) :=
  (h44_01 s).flip

theorem r7_01 : s.Rep ε 29 7 1 0 (letters s 7) :=
  (h11_01 s).flip

theorem r8_01 : s.Rep ε 29 8 1 0 (letters s 2) :=
  (h6_01 s).flip

theorem r10_01 : s.Rep ε 29 10 0 1 (letters s 0) :=
  (h3_01 s)

theorem r13_01 : s.Rep ε 29 13 0 1 (letters s 10) :=
  (h14_01 s)

theorem r15_01 : s.Rep ε 41 15 0 1 (letters s 19) :=
  (h20_01 s)

theorem r17_01 : s.Rep ε 74 17 0 1 (letters s 24) :=
  (h48_01 s)

theorem r33_02 : s.Rep ε 52 33 2 0 (letters s 23) :=
  (h46_02 s).flip

theorem r35_02 : s.Rep ε 29 35 2 0 (letters s 18) :=
  (h19_02 s).flip

theorem r36_02 : s.Rep ε 29 36 2 0 (letters s 5) :=
  (h10_02 s).flip

theorem r37_02 : s.Rep ε 29 37 2 0 (letters s 4) :=
  (h9_02 s).flip

theorem r39_02 : s.Rep ε 29 39 0 2 (letters s 1) :=
  (h4_02 s)

theorem r42_02 : s.Rep ε 29 42 0 2 (letters s 12) :=
  (h15_02 s)

theorem r43_02 : s.Rep ε 29 43 0 2 (letters s 13) :=
  (h16_02 s)

theorem r26_03 : s.Rep ε 29 26 0 3 (letters s 3) :=
  (h7_03 s)

theorem r18_03 : s.Rep ε 29 18 0 3 (letters s 6) :=
  (h23_03 s)

theorem r18_12 : s.Rep ε 62 18 2 1 (letters s 26) :=
  (h58_12 s).flip

theorem r20_12 : s.Rep ε 54 20 2 1 (letters s 21) :=
  (h40_12 s).flip

theorem r21_12 : s.Rep ε 88 21 2 1 (letters s 17) :=
  (h56_12 s).flip

theorem r35_13 : s.Rep ε 34 35 3 1 (letters s 16) :=
  (h18_13 s).flip

theorem r41_13 : s.Rep ε 57 41 3 1 (letters s 11) :=
  (h48_13 s).flip

theorem r42_13 : s.Rep ε 34 42 1 3 (letters s 9) :=
  (h13_13 s)

theorem r44_13 : s.Rep ε 57 44 1 3 (letters s 25) :=
  (h60_13 s)

theorem r7_23 : s.Rep ε 34 7 3 2 (letters s 15) :=
  (h17_23 s).flip

theorem r4_23 : s.Rep ε 34 4 3 2 (letters s 8) :=
  (h12_23 s).flip

theorem r3_23 : s.Rep ε 79 3 2 3 (letters s 14) :=
  (h57_23 s)

theorem r16_23 : s.Rep ε 34 16 2 3 (letters s 20) :=
  (h21_23 s)

theorem r3_01 : s.Rep ε 191 3 1 0 (letters s 25) :=
  Quick.right (r44_13 s) (h60_13 s) (h60_01 s).flip
    (Quick.clear s (z := 1) e60_03)

theorem r5_01 : s.Rep ε 114 5 1 0 (letters s 18) :=
  Quick.left (r35_02 s) (h19_02 s).flip (h19_01 s).flip
    (Quick.clear s (z := 1) e19_12)

theorem r6_01 : s.Rep ε 124 6 1 0 (letters s 9) :=
  Quick.right (r42_13 s) (h13_13 s) (h13_01 s).flip
    (Quick.clear s (z := 1) e13_03)

theorem r11_01 : s.Rep ε 102 11 0 1 (letters s 3) :=
  Quick.right (r26_03 s) (h8_03 s) (h8_01 s)
    (Quick.clear s (z := 2) e8_13)

theorem r12_01 : s.Rep ε 114 12 0 1 (letters s 6) :=
  Quick.right (r18_03 s) (h23_03 s) (h23_01 s)
    (Quick.clear s (z := 2) e23_13)

theorem r14_01 : s.Rep ε 114 14 0 1 (letters s 13) :=
  Quick.right (r43_02 s) (h16_02 s) (h16_01 s)
    (Quick.clear s (z := 1) e16_12)

theorem r16_01 : s.Rep ε 221 16 0 1 (letters s 20) :=
  Quick.both (r16_23 s) (h21_23 s) (h21_01 s)
    (Quick.clear s (z := 2) e21_02.flip)
    (Quick.clear s (z := 2) e21_13)

theorem r34_02 : s.Rep ε 124 34 2 0 (letters s 20) :=
  Quick.right (r16_23 s) (h22_23 s) (h22_02 s).flip
    (Quick.clear s (z := 1) e22_03)

theorem r38_02 : s.Rep ε 102 38 2 0 (letters s 2) :=
  Quick.left (r8_01 s) (h6_01 s).flip (h6_02 s).flip
    (Quick.clear s (z := 1) e6_12.flip)

theorem r40_02 : s.Rep ε 114 40 0 2 (letters s 3) :=
  Quick.right (r26_03 s) (h7_03 s) (h7_02 s)
    (Quick.clear s (z := 0) e7_23)

theorem r41_02 : s.Rep ε 124 41 0 2 (letters s 8) :=
  Quick.left (r4_23 s) (h12_23 s).flip (h12_02 s)
    (Quick.clear s (z := 1) e12_03)

theorem r44_02 : s.Rep ε 138 44 0 2 (letters s 19) :=
  Quick.right (r15_01 s) (h34_01 s) (h34_02 s)
    (Quick.clear s (z := 1) e34_12.flip)

theorem r30_03 : s.Rep ε 138 30 3 0 (letters s 22) :=
  Quick.left (r4_01 s) (h44_01 s).flip (h44_03 s).flip
    (Quick.clear s (z := 2) e44_13.flip)

theorem r22_03 : s.Rep ε 124 22 3 0 (letters s 16) :=
  Quick.right (r35_13 s) (h18_13 s).flip (h18_03 s).flip
    (Quick.clear s (z := 0) e18_01)

theorem r21_03 : s.Rep ε 124 21 3 0 (letters s 15) :=
  Quick.right (r7_23 s) (h17_23 s).flip (h17_03 s).flip
    (Quick.clear s (z := 2) e17_02)

theorem r29_03 : s.Rep ε 114 29 3 0 (letters s 7) :=
  Quick.left (r7_01 s) (h11_01 s).flip (h11_03 s).flip
    (Quick.clear s (z := 2) e11_13.flip)

theorem r24_03 : s.Rep ε 102 24 3 0 (letters s 5) :=
  Quick.left (r36_02 s) (h10_02 s).flip (h10_03 s).flip
    (Quick.clear s (z := 0) e10_23.flip)

theorem r25_03 : s.Rep ε 102 25 3 0 (letters s 4) :=
  Quick.left (r37_02 s) (h9_02 s).flip (h9_03 s).flip
    (Quick.clear s (z := 0) e9_23.flip)

theorem r27_03 : s.Rep ε 114 27 0 3 (letters s 0) :=
  Quick.right (r10_01 s) (h40_01 s) (h40_03 s)
    (Quick.clear s (z := 2) e40_13.flip)

theorem r28_03 : s.Rep ε 102 28 0 3 (letters s 1) :=
  Quick.right (r39_02 s) (h4_02 s) (h4_03 s)
    (Quick.clear s (z := 0) e4_23.flip)

theorem r23_03 : s.Rep ε 114 23 0 3 (letters s 10) :=
  Quick.right (r13_01 s) (h14_01 s) (h14_03 s)
    (Quick.clear s (z := 2) e14_13.flip)

theorem r31_03 : s.Rep ε 114 31 0 3 (letters s 12) :=
  Quick.right (r42_02 s) (h15_02 s) (h15_03 s)
    (Quick.clear s (z := 0) e15_23.flip)

theorem r20_03 : s.Rep ε 126 20 0 3 (letters s 19) :=
  Quick.right (r15_01 s) (h20_01 s) (h20_03 s)
    (Quick.clear s (z := 2) e20_13.flip)

theorem r32_03 : s.Rep ε 112 32 0 3 (letters s 20) :=
  Quick.left (r16_23 s) (h21_23 s) (h21_03 s)
    (Quick.clear s (z := 2) e21_02)

theorem r19_12 : s.Rep ε 176 19 2 1 (letters s 23) :=
  Quick.right (r33_02 s) (h46_02 s).flip (h46_12 s).flip
    (Quick.clear s (z := 0) e46_01.flip)

theorem r22_12 : s.Rep ε 129 22 2 1 (letters s 16) :=
  Quick.left (r35_13 s) (h18_13 s).flip (h18_12 s).flip
    (Quick.clear s (z := 0) e18_23)

theorem r23_12 : s.Rep ε 119 23 2 1 (letters s 10) :=
  Quick.left (r13_01 s) (h14_01 s) (h14_12 s).flip
    (Quick.clear s (z := 2) e14_02.flip)

theorem r24_12 : s.Rep ε 107 24 2 1 (letters s 5) :=
  Quick.right (r36_02 s) (h10_02 s).flip (h10_12 s).flip
    (Quick.clear s (z := 0) e10_01.flip)

theorem r25_12 : s.Rep ε 107 25 2 1 (letters s 4) :=
  Quick.right (r37_02 s) (h9_02 s).flip (h9_12 s).flip
    (Quick.clear s (z := 0) e9_01.flip)

theorem r26_12 : s.Rep ε 190 26 2 1 (letters s 3) :=
  Quick.both (r26_03 s) (h8_03 s) (h8_12 s).flip
    (Quick.clear s (z := 2) e8_02)
    (Quick.clear s (z := 2) e8_13)

theorem r28_12 : s.Rep ε 107 28 1 2 (letters s 1) :=
  Quick.left (r39_02 s) (h4_02 s) (h4_12 s)
    (Quick.clear s (z := 0) e4_01.flip)

theorem r29_12 : s.Rep ε 119 29 1 2 (letters s 7) :=
  Quick.right (r7_01 s) (h11_01 s).flip (h11_12 s)
    (Quick.clear s (z := 2) e11_02.flip)

theorem r30_12 : s.Rep ε 129 30 1 2 (letters s 8) :=
  Quick.left (r4_23 s) (h44_23 s).flip (h44_12 s)
    (Quick.clear s (z := 2) e44_13)

theorem r31_12 : s.Rep ε 119 31 1 2 (letters s 12) :=
  Quick.left (r42_02 s) (h15_02 s) (h15_12 s)
    (Quick.clear s (z := 0) e15_01.flip)

theorem r32_12 : s.Rep ε 129 32 1 2 (letters s 15) :=
  Quick.left (r7_23 s) (h17_23 s).flip (h17_12 s)
    (Quick.clear s (z := 2) e17_13)

theorem r33_13 : s.Rep ε 129 33 3 1 (letters s 8) :=
  Quick.right (r4_23 s) (h12_23 s).flip (h12_13 s).flip
    (Quick.clear s (z := 1) e12_12)

theorem r36_13 : s.Rep ε 190 36 3 1 (letters s 5) :=
  Quick.both (r36_02 s) (h10_02 s).flip (h10_13 s).flip
    (Quick.clear s (z := 0) e10_23)
    (Quick.clear s (z := 0) e10_01.flip)

theorem r43_13 : s.Rep ε 190 43 3 1 (letters s 4) :=
  Quick.both (r37_02 s) (h9_02 s).flip (h9_13 s).flip
    (Quick.clear s (z := 0) e9_23)
    (Quick.clear s (z := 0) e9_01.flip)

theorem r39_13 : s.Rep ε 226 39 3 1 (letters s 1) :=
  Quick.both (r39_02 s) (h5_02 s) (h5_13 s).flip
    (Quick.clear s (z := 1) e5_03)
    (Quick.clear s (z := 1) e5_12)

theorem r37_13 : s.Rep ε 107 37 3 1 (letters s 0) :=
  Quick.left (r10_01 s) (h3_01 s) (h3_13 s).flip
    (Quick.clear s (z := 1) e3_03.flip)

theorem r38_13 : s.Rep ε 107 38 1 3 (letters s 2) :=
  Quick.right (r8_01 s) (h6_01 s).flip (h6_13 s)
    (Quick.clear s (z := 1) e6_03.flip)

theorem r40_13 : s.Rep ε 119 40 1 3 (letters s 3) :=
  Quick.left (r26_03 s) (h7_03 s) (h7_13 s)
    (Quick.clear s (z := 0) e7_01.flip)

theorem r34_13 : s.Rep ε 129 34 1 3 (letters s 20) :=
  Quick.left (r16_23 s) (h22_23 s) (h22_13 s)
    (Quick.clear s (z := 1) e22_12)

theorem r14_23 : s.Rep ε 119 14 3 2 (letters s 13) :=
  Quick.left (r43_02 s) (h16_02 s) (h16_23 s).flip
    (Quick.clear s (z := 1) e16_03.flip)

theorem r17_23 : s.Rep ε 196 17 3 2 (letters s 11) :=
  Quick.right (r41_13 s) (h48_13 s).flip (h48_23 s).flip
    (Quick.clear s (z := 1) e48_12.flip)

theorem r13_23 : s.Rep ε 107 13 3 2 (letters s 1) :=
  Quick.left (r39_02 s) (h5_02 s) (h5_23 s).flip
    (Quick.clear s (z := 1) e5_03.flip)

theorem r10_23 : s.Rep ε 190 10 3 2 (letters s 0) :=
  Quick.both (r10_01 s) (h3_01 s) (h3_23 s).flip
    (Quick.clear s (z := 1) e3_03)
    (Quick.clear s (z := 1) e3_12.flip)

theorem r8_23 : s.Rep ε 190 8 2 3 (letters s 2) :=
  Quick.both (r8_01 s) (h6_01 s).flip (h6_23 s)
    (Quick.clear s (z := 1) e6_12)
    (Quick.clear s (z := 1) e6_03.flip)

theorem r11_23 : s.Rep ε 107 11 2 3 (letters s 3) :=
  Quick.left (r26_03 s) (h8_03 s) (h8_23 s)
    (Quick.clear s (z := 2) e8_02.flip)

theorem r12_23 : s.Rep ε 119 12 2 3 (letters s 6) :=
  Quick.left (r18_03 s) (h58_03 s) (h58_23 s)
    (Quick.clear s (z := 2) e58_02.flip)

theorem r6_23 : s.Rep ε 129 6 2 3 (letters s 9) :=
  Quick.left (r42_13 s) (h13_13 s) (h13_23 s)
    (Quick.clear s (z := 1) e13_12.flip)

theorem r5_23 : s.Rep ε 119 5 2 3 (letters s 18) :=
  Quick.right (r35_02 s) (h19_02 s).flip (h19_23 s)
    (Quick.clear s (z := 1) e19_03.flip)

theorem r15_23 : s.Rep ε 250 15 2 3 (letters s 19) :=
  Quick.both (r15_01 s) (h20_01 s) (h20_23 s)
    (Quick.clear s (z := 2) e20_02)
    (Quick.clear s (z := 2) e20_13.flip)

theorem r9_01 : s.Rep ε 197 9 1 0 (letters s 1) :=
  Quick.right (r28_12 s) (h36_12 s) (h36_01 s).flip
    (Quick.clear s (z := 2) e36_02)

theorem r19_03 : s.Rep ε 242 19 3 0 (letters s 8) :=
  Quick.right (r33_13 s) (h46_13 s).flip (h46_03 s).flip
    (Quick.clear s (z := 0) e46_01)

theorem r27_12 : s.Rep ε 285 27 1 2 (letters s 0) :=
  Quick.left (r10_23 s) (h23_23 s).flip (h23_12 s)
    (Quick.clear s (z := 2) e23_13)

theorem r9_23 : s.Rep ε 192 9 2 3 (letters s 1) :=
  Quick.left (r28_03 s) (h36_03 s) (h36_23 s)
    (Quick.clear s (z := 2) e36_02.flip)

def fee : Fin 27 → ℕ
  | 0 => 29
  | 1 => 29
  | 2 => 29
  | 3 => 29
  | 4 => 29
  | 5 => 29
  | 6 => 29
  | 7 => 29
  | 8 => 34
  | 9 => 34
  | 10 => 29
  | 11 => 57
  | 12 => 29
  | 13 => 29
  | 14 => 79
  | 15 => 34
  | 16 => 34
  | 17 => 88
  | 18 => 29
  | 19 => 41
  | 20 => 34
  | 21 => 54
  | 22 => 41
  | 23 => 52
  | 24 => 74
  | 25 => 57
  | _ => 62

theorem mirror_all : ∀ i, Crest.Moves s.Z ε (fee i) (letters s i) (partners s i) := by
  intro i
  fin_cases i
  · exact (h3_01 s)
  · exact (h4_02 s)
  · exact (h6_01 s).flip
  · exact (h7_03 s)
  · exact (h9_02 s).flip
  · exact (h10_02 s).flip
  · exact (h23_03 s)
  · exact (h11_01 s).flip
  · exact (h12_23 s).flip
  · exact (h13_13 s)
  · exact (h14_01 s)
  · exact (h48_13 s).flip
  · exact (h15_02 s)
  · exact (h16_02 s)
  · exact (h57_23 s)
  · exact (h17_23 s).flip
  · exact (h18_13 s).flip
  · exact (h56_12 s).flip
  · exact (h19_02 s).flip
  · exact (h20_01 s)
  · exact (h21_23 s)
  · exact (h40_12 s).flip
  · exact (h44_01 s).flip
  · exact (h46_02 s).flip
  · exact (h48_01 s)
  · exact (h60_13 s)
  · exact (h58_12 s).flip

#print axioms mirror_all

end
end MIPStar.Connes.Phase3Gap.FastFold
