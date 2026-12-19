import Connes.Phase3Wing.RushWingHits

/-! Same Twine.Frame table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Wing.RushWing
open Phase3Gap Square Win Twine.Frame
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

theorem r4_01 : s.Rep ε 29 4 1 0 (letters s 10) :=
  (h13_01 s).flip

theorem r6_01 : s.Rep ε 29 6 1 0 (letters s 8) :=
  (h10_01 s).flip

theorem r22_02 : s.Rep ε 233 22 2 0 (letters s 15) :=
  (h18_02 s).flip

theorem r25_02 : s.Rep ε 29 25 2 0 (letters s 9) :=
  (h12_02 s).flip

theorem r28_02 : s.Rep ε 63 28 2 0 (letters s 4) :=
  (h8_02 s).flip

theorem r29_02 : s.Rep ε 100 29 0 2 (letters s 2) :=
  (h6_02 s)

theorem r30_02 : s.Rep ε 237 30 0 2 (letters s 14) :=
  (h48_02 s)

theorem r21_03 : s.Rep ε 29 21 3 0 (letters s 19) :=
  (h22_03 s).flip

theorem r20_03 : s.Rep ε 148 20 3 0 (letters s 17) :=
  (h21_03 s).flip

theorem r17_03 : s.Rep ε 29 17 3 0 (letters s 7) :=
  (h9_03 s).flip

theorem r11_03 : s.Rep ε 29 11 0 3 (letters s 0) :=
  (h3_03 s)

theorem r15_03 : s.Rep ε 254 15 0 3 (letters s 5) :=
  (h28_03 s)

theorem r11_12 : s.Rep ε 71 11 2 1 (letters s 18) :=
  (h35_12 s).flip

theorem r12_12 : s.Rep ε 105 12 2 1 (letters s 13) :=
  (h17_12 s).flip

theorem r13_12 : s.Rep ε 34 13 2 1 (letters s 11) :=
  (h15_12 s).flip

theorem r17_12 : s.Rep ε 54 17 1 2 (letters s 6) :=
  (h40_12 s)

theorem r30_13 : s.Rep ε 131 30 3 1 (letters s 12) :=
  (h39_13 s).flip

theorem r31_13 : s.Rep ε 34 31 3 1 (letters s 3) :=
  (h7_13 s).flip

theorem r9_23 : s.Rep ε 34 9 3 2 (letters s 16) :=
  (h19_23 s).flip

theorem r8_23 : s.Rep ε 68 8 3 2 (letters s 1) :=
  (h5_23 s).flip

theorem r3_01 : s.Rep ε 102 3 1 0 (letters s 19) :=
  Quick.left (r21_03 s) (h22_03 s).flip (h22_01 s).flip
    (Quick.clear s (z:=2) e22_13)

theorem r5_01 : s.Rep ε 102 5 1 0 (letters s 9) :=
  Quick.left (r25_02 s) (h12_02 s).flip (h12_01 s).flip
    (Quick.clear s (z:=1) e12_12)

theorem r7_01 : s.Rep ε 114 7 0 1 (letters s 0) :=
  Quick.right (r11_03 s) (h4_03 s) (h4_01 s)
    (Quick.clear s (z:=2) e4_13)

theorem r8_01 : s.Rep ε 499 8 0 1 (letters s 1) :=
  Quick.both (r8_23 s) (h5_23 s).flip (h5_01 s)
    (Quick.clear s (z:=1) e5_03.flip) (Quick.clear s (z:=1) e5_12)

theorem r9_01 : s.Rep ε 287 9 0 1 (letters s 16) :=
  Quick.both (r9_23 s) (h19_23 s).flip (h19_01 s)
    (Quick.clear s (z:=1) e19_03.flip) (Quick.clear s (z:=1) e19_12)

theorem r23_02 : s.Rep ε 124 23 2 0 (letters s 11) :=
  Quick.right (r13_12 s) (h16_12 s).flip (h16_02 s).flip
    (Quick.clear s (z:=0) e16_01)

theorem r24_02 : s.Rep ε 114 24 2 0 (letters s 10) :=
  Quick.left (r4_01 s) (h13_01 s).flip (h13_02 s).flip
    (Quick.clear s (z:=1) e13_12.flip)

theorem r26_02 : s.Rep ε 102 26 2 0 (letters s 8) :=
  Quick.left (r6_01 s) (h10_01 s).flip (h10_02 s).flip
    (Quick.clear s (z:=1) e10_12.flip)

theorem r27_02 : s.Rep ε 114 27 2 0 (letters s 7) :=
  Quick.left (r17_03 s) (h9_03 s).flip (h9_02 s).flip
    (Quick.clear s (z:=0) e9_23)

theorem r19_03 : s.Rep ε 124 19 3 0 (letters s 16) :=
  Quick.right (r9_23 s) (h20_23 s).flip (h20_03 s).flip
    (Quick.clear s (z:=2) e20_02)

theorem r18_03 : s.Rep ε 102 18 3 0 (letters s 8) :=
  Quick.left (r6_01 s) (h11_01 s).flip (h11_03 s).flip
    (Quick.clear s (z:=2) e11_13.flip)

theorem r16_03 : s.Rep ε 214 16 3 0 (letters s 4) :=
  Quick.left (r28_02 s) (h23_02 s).flip (h23_03 s).flip
    (Quick.clear s (z:=0) e23_23.flip)

theorem r14_03 : s.Rep ε 124 14 3 0 (letters s 3) :=
  Quick.right (r31_13 s) (h7_13 s).flip (h7_03 s).flip
    (Quick.clear s (z:=0) e7_01)

theorem r13_03 : s.Rep ε 287 13 0 3 (letters s 11) :=
  Quick.both (r13_12 s) (h15_12 s).flip (h15_03 s)
    (Quick.clear s (z:=2) e15_02.flip) (Quick.clear s (z:=2) e15_13.flip)

theorem r12_03 : s.Rep ε 732 12 0 3 (letters s 13) :=
  Quick.both (r12_12 s) (h17_12 s).flip (h17_03 s)
    (Quick.clear s (z:=2) e17_02.flip) (Quick.clear s (z:=2) e17_13.flip)

theorem r14_12 : s.Rep ε 129 14 2 1 (letters s 3) :=
  Quick.left (r31_13 s) (h7_13 s).flip (h7_12 s).flip
    (Quick.clear s (z:=0) e7_23)

theorem r15_12 : s.Rep ε 292 15 1 2 (letters s 0) :=
  Quick.both (r11_03 s) (h3_03 s) (h3_12 s)
    (Quick.clear s (z:=0) e3_01) (Quick.clear s (z:=0) e3_23)

theorem r18_12 : s.Rep ε 107 18 1 2 (letters s 8) :=
  Quick.right (r6_01 s) (h11_01 s).flip (h11_12 s)
    (Quick.clear s (z:=2) e11_02.flip)

theorem r19_12 : s.Rep ε 129 19 1 2 (letters s 16) :=
  Quick.left (r9_23 s) (h20_23 s).flip (h20_12 s)
    (Quick.clear s (z:=2) e20_13)

theorem r20_12 : s.Rep ε 1034 20 1 2 (letters s 17) :=
  Quick.both (r20_03 s) (h21_03 s).flip (h21_12 s)
    (Quick.clear s (z:=2) e21_13.flip) (Quick.clear s (z:=2) e21_02.flip)

theorem r21_12 : s.Rep ε 190 21 1 2 (letters s 19) :=
  Quick.both (r21_03 s) (h22_03 s).flip (h22_12 s)
    (Quick.clear s (z:=2) e22_13.flip) (Quick.clear s (z:=2) e22_02.flip)

theorem r23_13 : s.Rep ε 129 23 3 1 (letters s 11) :=
  Quick.left (r13_12 s) (h16_12 s).flip (h16_13 s).flip
    (Quick.clear s (z:=0) e16_23.flip)

theorem r27_13 : s.Rep ε 119 27 3 1 (letters s 7) :=
  Quick.right (r17_03 s) (h9_03 s).flip (h9_13 s).flip
    (Quick.clear s (z:=0) e9_01.flip)

theorem r29_13 : s.Rep ε 737 29 3 1 (letters s 2) :=
  Quick.both (r29_02 s) (h6_02 s) (h6_13 s).flip
    (Quick.clear s (z:=1) e6_03) (Quick.clear s (z:=1) e6_12)

theorem r28_13 : s.Rep ε 420 28 1 3 (letters s 4) :=
  Quick.both (r28_02 s) (h8_02 s).flip (h8_13 s)
    (Quick.clear s (z:=1) e8_12.flip) (Quick.clear s (z:=1) e8_03.flip)

theorem r26_13 : s.Rep ε 107 26 1 3 (letters s 8) :=
  Quick.right (r6_01 s) (h10_01 s).flip (h10_13 s)
    (Quick.clear s (z:=1) e10_03.flip)

theorem r25_13 : s.Rep ε 190 25 1 3 (letters s 9) :=
  Quick.both (r25_02 s) (h12_02 s).flip (h12_13 s)
    (Quick.clear s (z:=1) e12_12.flip) (Quick.clear s (z:=1) e12_03.flip)

theorem r24_13 : s.Rep ε 119 24 1 3 (letters s 10) :=
  Quick.right (r4_01 s) (h13_01 s).flip (h13_13 s)
    (Quick.clear s (z:=1) e13_03.flip)

theorem r22_13 : s.Rep ε 1567 22 1 3 (letters s 15) :=
  Quick.both (r22_02 s) (h18_02 s).flip (h18_13 s)
    (Quick.clear s (z:=1) e18_12.flip) (Quick.clear s (z:=1) e18_03.flip)

theorem r3_23 : s.Rep ε 107 3 3 2 (letters s 19) :=
  Quick.right (r21_03 s) (h22_03 s).flip (h22_23 s).flip
    (Quick.clear s (z:=2) e22_02.flip)

theorem r4_23 : s.Rep ε 292 4 3 2 (letters s 10) :=
  Quick.both (r4_01 s) (h14_01 s).flip (h14_23 s).flip
    (Quick.clear s (z:=2) e14_13) (Quick.clear s (z:=2) e14_02.flip)

theorem r10_23 : s.Rep ε 190 10 3 2 (letters s 8) :=
  Quick.both (r6_01 s) (h11_01 s).flip (h11_23 s).flip
    (Quick.clear s (z:=2) e11_13) (Quick.clear s (z:=2) e11_02.flip)

theorem r7_23 : s.Rep ε 119 7 2 3 (letters s 0) :=
  Quick.left (r11_03 s) (h4_03 s) (h4_23 s)
    (Quick.clear s (z:=2) e4_02.flip)

theorem r6_23 : s.Rep ε 190 6 2 3 (letters s 8) :=
  Quick.both (r6_01 s) (h10_01 s).flip (h10_23 s)
    (Quick.clear s (z:=1) e10_12) (Quick.clear s (z:=1) e10_03.flip)

theorem r5_23 : s.Rep ε 107 5 2 3 (letters s 9) :=
  Quick.right (r25_02 s) (h12_02 s).flip (h12_23 s)
    (Quick.clear s (z:=1) e12_03.flip)

theorem r16_12 : s.Rep ε 620 16 1 2 (letters s 4) :=
  Quick.right (r28_13 s) (h23_13 s) (h23_12 s)
    (Quick.clear s (z:=0) e23_23)

end
end MIPStar.Connes.Phase3Wing.RushWing
