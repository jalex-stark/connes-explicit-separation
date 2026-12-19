import Connes.Phase3Gap.RushSaberHits

/-! Same Saber table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.RushSaber
open Square Win Saber
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

def letters : Fin 20 → U d
  | 0 => s.ray 3 3 0 false
  | 1 => s.ray 5 1 0 false
  | 2 => s.ray 6 1 2 false
  | 3 => s.ray 7 2 0 false
  | 4 => s.ray 8 2 1 false
  | 5 => s.ray 26 3 1 false
  | 6 => s.ray 9 1 3 false
  | 7 => s.ray 10 0 2 false
  | 8 => s.ray 11 3 0 false
  | 9 => s.ray 12 0 3 false
  | 10 => s.ray 13 0 3 false
  | 11 => s.ray 14 3 1 false
  | 12 => s.ray 21 2 0 false
  | 13 => s.ray 15 0 2 false
  | 14 => s.ray 45 2 3 false
  | 15 => s.ray 16 2 1 false
  | 16 => s.ray 17 2 0 false
  | 17 => s.ray 19 3 0 false
  | 18 => s.ray 32 2 3 false
  | _ => s.ray 40 1 3 false

/-- The corresponding oriented mirrors. -/
def partners : Fin 20 → U k
  | 0 => s.mirror 14 3 0
  | 1 => s.mirror 6 1 0
  | 2 => s.mirror 15 1 2
  | 3 => s.mirror 23 2 0
  | 4 => s.mirror 13 2 1
  | 5 => s.mirror 27 3 1
  | 6 => s.mirror 21 1 3
  | 7 => s.mirror 25 0 2
  | 8 => s.mirror 17 3 0
  | 9 => s.mirror 12 0 3
  | 10 => s.mirror 11 0 3
  | 11 => s.mirror 20 3 1
  | 12 => s.mirror 20 2 0
  | 13 => s.mirror 28 0 2
  | 14 => s.mirror 4 2 3
  | 15 => s.mirror 10 2 1
  | 16 => s.mirror 19 2 0
  | 17 => s.mirror 18 3 0
  | 18 => s.mirror 7 2 3
  | _ => s.mirror 25 1 3

theorem r6_01 : s.Rep ε 332 6 1 0 (letters s 1) :=
  (h5_01 s).flip

theorem r19_02 : s.Rep ε 29 19 2 0 (letters s 16) :=
  (h17_02 s).flip

theorem r20_02 : s.Rep ε 98 20 2 0 (letters s 12) :=
  (h21_02 s).flip

theorem r23_02 : s.Rep ε 100 23 2 0 (letters s 3) :=
  (h7_02 s).flip

theorem r25_02 : s.Rep ε 29 25 0 2 (letters s 7) :=
  (h10_02 s)

theorem r28_02 : s.Rep ε 100 28 0 2 (letters s 13) :=
  (h15_02 s)

theorem r18_03 : s.Rep ε 148 18 3 0 (letters s 17) :=
  (h19_03 s).flip

theorem r17_03 : s.Rep ε 500 17 3 0 (letters s 8) :=
  (h11_03 s).flip

theorem r14_03 : s.Rep ε 29 14 3 0 (letters s 0) :=
  (h3_03 s).flip

theorem r12_03 : s.Rep ε 29 12 0 3 (letters s 9) :=
  (h12_03 s)

theorem r11_03 : s.Rep ε 29 11 0 3 (letters s 10) :=
  (h13_03 s)

theorem r10_12 : s.Rep ε 238 10 2 1 (letters s 15) :=
  (h16_12 s).flip

theorem r13_12 : s.Rep ε 34 13 2 1 (letters s 4) :=
  (h8_12 s).flip

theorem r15_12 : s.Rep ε 771 15 1 2 (letters s 2) :=
  (h6_12 s)

theorem r20_13 : s.Rep ε 70 20 3 1 (letters s 11) :=
  (h14_13 s).flip

theorem r27_13 : s.Rep ε 332 27 3 1 (letters s 5) :=
  (h26_13 s).flip

theorem r21_13 : s.Rep ε 34 21 1 3 (letters s 6) :=
  (h9_13 s)

theorem r25_13 : s.Rep ε 54 25 1 3 (letters s 19) :=
  (h40_13 s)

theorem r4_23 : s.Rep ε 217 4 2 3 (letters s 14) :=
  (h45_23 s)

theorem r7_23 : s.Rep ε 54 7 2 3 (letters s 18) :=
  (h32_23 s)

theorem r3_01 : s.Rep ε 114 3 1 0 (letters s 16) :=
  Quick.left (r19_02 s) (h17_02 s).flip (h17_01 s).flip
    (Quick.clear s (z:=1) e17_12)

theorem r4_01 : s.Rep ε 318 4 1 0 (letters s 12) :=
  Quick.left (r20_02 s) (h21_02 s).flip (h21_01 s).flip
    (Quick.clear s (z:=1) e21_12)

theorem r5_01 : s.Rep ε 112 5 1 0 (letters s 6) :=
  Quick.right (r21_13 s) (h9_13 s) (h9_01 s).flip
    (Quick.clear s (z:=1) e9_03)

theorem r7_01 : s.Rep ε 112 7 0 1 (letters s 4) :=
  Quick.left (r13_12 s) (h8_12 s).flip (h8_01 s)
    (Quick.clear s (z:=2) e8_02)

theorem r8_01 : s.Rep ε 102 8 0 1 (letters s 9) :=
  Quick.right (r12_03 s) (h12_03 s) (h12_01 s)
    (Quick.clear s (z:=2) e12_13)

theorem r9_01 : s.Rep ε 102 9 0 1 (letters s 10) :=
  Quick.right (r11_03 s) (h13_03 s) (h13_01 s)
    (Quick.clear s (z:=2) e13_13)

theorem r21_02 : s.Rep ε 185 21 2 0 (letters s 6) :=
  Quick.both (r21_13 s) (h9_13 s) (h9_02 s).flip
    (Quick.clear s (z:=1) e9_12) (Quick.clear s (z:=1) e9_03)

theorem r22_02 : s.Rep ε 124 22 2 0 (letters s 4) :=
  Quick.right (r13_12 s) (h20_12 s).flip (h20_02 s).flip
    (Quick.clear s (z:=0) e20_01)

theorem r24_02 : s.Rep ε 114 24 2 0 (letters s 0) :=
  Quick.left (r14_03 s) (h4_03 s).flip (h4_02 s).flip
    (Quick.clear s (z:=0) e4_23)

theorem r27_02 : s.Rep ε 365 27 0 2 (letters s 11) :=
  Quick.both (r20_13 s) (h14_13 s).flip (h14_02 s)
    (Quick.clear s (z:=1) e14_03.flip) (Quick.clear s (z:=1) e14_12.flip)

theorem r15_03 : s.Rep ε 4887 15 3 0 (letters s 2) :=
  Quick.both (r15_12 s) (h6_12 s) (h6_03 s).flip
    (Quick.clear s (z:=2) e6_13) (Quick.clear s (z:=2) e6_02)

theorem r13_03 : s.Rep ε 185 13 0 3 (letters s 4) :=
  Quick.both (r13_12 s) (h8_12 s).flip (h8_03 s)
    (Quick.clear s (z:=2) e8_02.flip) (Quick.clear s (z:=2) e8_13.flip)

theorem r16_03 : s.Rep ε 114 16 0 3 (letters s 7) :=
  Quick.right (r25_02 s) (h10_02 s) (h10_03 s)
    (Quick.clear s (z:=0) e10_23.flip)

theorem r10_03 : s.Rep ε 1562 10 0 3 (letters s 15) :=
  Quick.both (r10_12 s) (h16_12 s).flip (h16_03 s)
    (Quick.clear s (z:=2) e16_02.flip) (Quick.clear s (z:=2) e16_13.flip)

theorem r11_12 : s.Rep ε 190 11 2 1 (letters s 10) :=
  Quick.both (r11_03 s) (h13_03 s) (h13_12 s).flip
    (Quick.clear s (z:=2) e13_02) (Quick.clear s (z:=2) e13_13)

theorem r12_12 : s.Rep ε 190 12 2 1 (letters s 9) :=
  Quick.both (r12_03 s) (h12_03 s) (h12_12 s).flip
    (Quick.clear s (z:=2) e12_02) (Quick.clear s (z:=2) e12_13)

theorem r14_12 : s.Rep ε 292 14 1 2 (letters s 0) :=
  Quick.both (r14_03 s) (h3_03 s).flip (h3_12 s)
    (Quick.clear s (z:=2) e3_13.flip) (Quick.clear s (z:=2) e3_02.flip)

theorem r16_12 : s.Rep ε 119 16 1 2 (letters s 7) :=
  Quick.left (r25_02 s) (h10_02 s) (h10_12 s)
    (Quick.clear s (z:=0) e10_01.flip)

theorem r17_12 : s.Rep ε 2545 17 1 2 (letters s 8) :=
  Quick.both (r17_03 s) (h11_03 s).flip (h11_12 s)
    (Quick.clear s (z:=2) e11_13.flip) (Quick.clear s (z:=2) e11_02.flip)

theorem r18_12 : s.Rep ε 1034 18 1 2 (letters s 17) :=
  Quick.both (r18_03 s) (h19_03 s).flip (h19_12 s)
    (Quick.clear s (z:=2) e19_13.flip) (Quick.clear s (z:=2) e19_02.flip)

theorem r19_13 : s.Rep ε 292 19 3 1 (letters s 16) :=
  Quick.both (r19_02 s) (h18_02 s).flip (h18_13 s).flip
    (Quick.clear s (z:=0) e18_23) (Quick.clear s (z:=0) e18_01.flip)

theorem r28_13 : s.Rep ε 737 28 3 1 (letters s 13) :=
  Quick.both (r28_02 s) (h15_02 s) (h15_13 s).flip
    (Quick.clear s (z:=1) e15_03) (Quick.clear s (z:=1) e15_12)

theorem r26_13 : s.Rep ε 1520 26 3 1 (letters s 8) :=
  Quick.right (r17_03 s) (h39_03 s).flip (h39_13 s).flip
    (Quick.clear s (z:=0) e39_01.flip)

theorem r23_13 : s.Rep ε 545 23 3 1 (letters s 3) :=
  Quick.both (r23_02 s) (h7_02 s).flip (h7_13 s).flip
    (Quick.clear s (z:=0) e7_23) (Quick.clear s (z:=0) e7_01.flip)

theorem r24_13 : s.Rep ε 119 24 3 1 (letters s 0) :=
  Quick.right (r14_03 s) (h4_03 s).flip (h4_13 s).flip
    (Quick.clear s (z:=0) e4_01.flip)

theorem r6_23 : s.Rep ε 2185 6 3 2 (letters s 1) :=
  Quick.both (r6_01 s) (h5_01 s).flip (h5_23 s).flip
    (Quick.clear s (z:=2) e5_13) (Quick.clear s (z:=2) e5_02.flip)

theorem r5_23 : s.Rep ε 117 5 2 3 (letters s 6) :=
  Quick.left (r21_13 s) (h9_13 s) (h9_23 s)
    (Quick.clear s (z:=1) e9_12.flip)

theorem r8_23 : s.Rep ε 107 8 2 3 (letters s 9) :=
  Quick.left (r12_03 s) (h12_03 s) (h12_23 s)
    (Quick.clear s (z:=2) e12_02.flip)

theorem r9_23 : s.Rep ε 107 9 2 3 (letters s 10) :=
  Quick.left (r11_03 s) (h13_03 s) (h13_23 s)
    (Quick.clear s (z:=2) e13_02.flip)

theorem r3_23 : s.Rep ε 119 3 2 3 (letters s 16) :=
  Quick.right (r19_02 s) (h17_02 s).flip (h17_23 s)
    (Quick.clear s (z:=1) e17_03.flip)

theorem r26_02 : s.Rep ε 3565 26 0 2 (letters s 8) :=
  Quick.left (r17_12 s) (h39_12 s) (h39_02 s)
    (Quick.clear s (z:=0) e39_01)

theorem r22_13 : s.Rep ε 275 22 1 3 (letters s 4) :=
  Quick.left (r13_03 s) (h20_03 s) (h20_13 s)
    (Quick.clear s (z:=0) e20_01.flip)

end
end MIPStar.Connes.Phase3Gap.RushSaber
