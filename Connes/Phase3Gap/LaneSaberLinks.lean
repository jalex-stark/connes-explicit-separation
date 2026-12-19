import Connes.Phase3Gap.LaneSaberHits

/-! Same Saber table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.LaneSaber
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

theorem r6_01 : s.Rep ε 85 6 1 0 (letters s 1) :=
  (h5_01 s).flip

theorem r19_02 : s.Rep ε 28 19 2 0 (letters s 16) :=
  (h17_02 s).flip

theorem r20_02 : s.Rep ε 56 20 2 0 (letters s 12) :=
  (h21_02 s).flip

theorem r23_02 : s.Rep ε 67 23 2 0 (letters s 3) :=
  (h7_02 s).flip

theorem r25_02 : s.Rep ε 28 25 0 2 (letters s 7) :=
  (h10_02 s)

theorem r28_02 : s.Rep ε 67 28 0 2 (letters s 13) :=
  (h15_02 s)

theorem r18_03 : s.Rep ε 96 18 3 0 (letters s 17) :=
  (h19_03 s).flip

theorem r17_03 : s.Rep ε 42 17 3 0 (letters s 8) :=
  (h11_03 s).flip

theorem r14_03 : s.Rep ε 28 14 3 0 (letters s 0) :=
  (h3_03 s).flip

theorem r12_03 : s.Rep ε 28 12 0 3 (letters s 9) :=
  (h12_03 s)

theorem r11_03 : s.Rep ε 28 11 0 3 (letters s 10) :=
  (h13_03 s)

theorem r10_12 : s.Rep ε 113 10 2 1 (letters s 15) :=
  (h16_12 s).flip

theorem r13_12 : s.Rep ε 33 13 2 1 (letters s 4) :=
  (h8_12 s).flip

theorem r15_12 : s.Rep ε 92 15 1 2 (letters s 2) :=
  (h6_12 s)

theorem r20_13 : s.Rep ε 49 20 3 1 (letters s 11) :=
  (h14_13 s).flip

theorem r27_13 : s.Rep ε 96 27 3 1 (letters s 5) :=
  (h26_13 s).flip

theorem r21_13 : s.Rep ε 33 21 1 3 (letters s 6) :=
  (h9_13 s)

theorem r25_13 : s.Rep ε 43 25 1 3 (letters s 19) :=
  (h40_13 s)

theorem r4_23 : s.Rep ε 100 4 2 3 (letters s 14) :=
  (h45_23 s)

theorem r7_23 : s.Rep ε 43 7 2 3 (letters s 18) :=
  (h32_23 s)

theorem r3_01 : s.Rep ε 48 3 1 0 (letters s 16) :=
  Lane.left (h17_01 s).flip
      (Lane.forward s (z:=1) e17_12)

theorem r4_01 : s.Rep ε 77 4 1 0 (letters s 12) :=
  Lane.left (h21_01 s).flip
      (Lane.forward s (z:=1) e21_12)

theorem r5_01 : s.Rep ε 32 5 1 0 (letters s 6) :=
  Lane.right (h9_01 s).flip
      (Lane.back s (z:=1) e9_03)

theorem r7_01 : s.Rep ε 32 7 0 1 (letters s 4) :=
  Lane.left (h8_01 s)
      (Lane.back s (z:=2) e8_02)

theorem r8_01 : s.Rep ε 42 8 0 1 (letters s 9) :=
  Lane.right (h12_01 s)
      (Lane.forward s (z:=2) e12_13)

theorem r9_01 : s.Rep ε 42 9 0 1 (letters s 10) :=
  Lane.right (h13_01 s)
      (Lane.forward s (z:=2) e13_13)

theorem r21_02 : s.Rep ε 46 21 2 0 (letters s 6) :=
  Lane.two (h9_02 s).flip
      (Lane.forward s (z:=1) e9_12) (Lane.back s (z:=1) e9_03)

theorem r22_02 : s.Rep ε 104 22 2 0 (letters s 4) :=
  Lane.continueRep (r13_12 s) (h20_12 s).flip
    (Lane.right (h20_02 s).flip
      (Lane.back s (z:=0) e20_01))

theorem r24_02 : s.Rep ε 104 24 2 0 (letters s 0) :=
  Lane.continueRep (r14_03 s) (h4_03 s).flip
    (Lane.left (h4_02 s).flip
      (Lane.forward s (z:=0) e4_23))

theorem r27_02 : s.Rep ε 62 27 0 2 (letters s 11) :=
  Lane.two (h14_02 s)
      (Lane.forward s (z:=1) e14_03.flip) (Lane.forward s (z:=1) e14_12.flip)

theorem r15_03 : s.Rep ε 128 15 3 0 (letters s 2) :=
  Lane.two (h6_03 s).flip
      (Lane.forward s (z:=2) e6_13) (Lane.back s (z:=2) e6_02)

theorem r13_03 : s.Rep ε 46 13 0 3 (letters s 4) :=
  Lane.two (h8_03 s)
      (Lane.forward s (z:=2) e8_02.flip) (Lane.forward s (z:=2) e8_13.flip)

theorem r16_03 : s.Rep ε 48 16 0 3 (letters s 7) :=
  Lane.right (h10_03 s)
      (Lane.forward s (z:=0) e10_23.flip)

theorem r10_03 : s.Rep ε 142 10 0 3 (letters s 15) :=
  Lane.two (h16_03 s)
      (Lane.forward s (z:=2) e16_02.flip) (Lane.forward s (z:=2) e16_13.flip)

theorem r11_12 : s.Rep ε 51 11 2 1 (letters s 10) :=
  Lane.two (h13_12 s).flip
      (Lane.back s (z:=2) e13_02) (Lane.forward s (z:=2) e13_13)

theorem r12_12 : s.Rep ε 51 12 2 1 (letters s 9) :=
  Lane.two (h12_12 s).flip
      (Lane.back s (z:=2) e12_02) (Lane.forward s (z:=2) e12_13)

theorem r14_12 : s.Rep ε 74 14 1 2 (letters s 0) :=
  Lane.two (h3_12 s)
      (Lane.forward s (z:=2) e3_13.flip) (Lane.forward s (z:=2) e3_02.flip)

theorem r16_12 : s.Rep ε 43 16 1 2 (letters s 7) :=
  Lane.left (h10_12 s)
      (Lane.forward s (z:=0) e10_01.flip)

theorem r17_12 : s.Rep ε 65 17 1 2 (letters s 8) :=
  Lane.two (h11_12 s)
      (Lane.forward s (z:=2) e11_13.flip) (Lane.forward s (z:=2) e11_02.flip)

theorem r18_12 : s.Rep ε 142 18 1 2 (letters s 17) :=
  Lane.two (h19_12 s)
      (Lane.forward s (z:=2) e19_13.flip) (Lane.forward s (z:=2) e19_02.flip)

theorem r19_13 : s.Rep ε 130 19 3 1 (letters s 16) :=
  Lane.continueRep (r19_02 s) (h18_02 s).flip
    (Lane.two (h18_13 s).flip
      (Lane.forward s (z:=0) e18_23) (Lane.forward s (z:=0) e18_01.flip))

theorem r28_13 : s.Rep ε 114 28 3 1 (letters s 13) :=
  Lane.two (h15_13 s).flip
      (Lane.back s (z:=1) e15_03) (Lane.forward s (z:=1) e15_12)

theorem r26_13 : s.Rep ε 141 26 3 1 (letters s 8) :=
  Lane.continueRep (r17_03 s) (h39_03 s).flip
    (Lane.right (h39_13 s).flip
      (Lane.forward s (z:=0) e39_01.flip))

theorem r23_13 : s.Rep ε 90 23 3 1 (letters s 3) :=
  Lane.two (h7_13 s).flip
      (Lane.forward s (z:=0) e7_23) (Lane.forward s (z:=0) e7_01.flip)

theorem r24_13 : s.Rep ε 99 24 3 1 (letters s 0) :=
  Lane.continueRep (r14_03 s) (h4_03 s).flip
    (Lane.right (h4_13 s).flip
      (Lane.forward s (z:=0) e4_01.flip))

theorem r6_23 : s.Rep ε 85 6 3 2 (letters s 1) :=
  Lane.two (h5_23 s).flip
      (Lane.forward s (z:=2) e5_13) (Lane.forward s (z:=2) e5_02.flip)

theorem r5_23 : s.Rep ε 47 5 2 3 (letters s 6) :=
  Lane.left (h9_23 s)
      (Lane.forward s (z:=1) e9_12.flip)

theorem r8_23 : s.Rep ε 37 8 2 3 (letters s 9) :=
  Lane.left (h12_23 s)
      (Lane.forward s (z:=2) e12_02.flip)

theorem r9_23 : s.Rep ε 37 9 2 3 (letters s 10) :=
  Lane.left (h13_23 s)
      (Lane.forward s (z:=2) e13_02.flip)

theorem r3_23 : s.Rep ε 43 3 2 3 (letters s 16) :=
  Lane.right (h17_23 s)
      (Lane.forward s (z:=1) e17_03.flip)

theorem r26_02 : s.Rep ε 164 26 0 2 (letters s 8) :=
  Lane.continueRep (r17_12 s) (h39_12 s)
    (Lane.left (h39_02 s)
      (Lane.back s (z:=0) e39_01))

theorem r22_13 : s.Rep ε 117 22 1 3 (letters s 4) :=
  Lane.continueRep (r13_03 s) (h20_03 s)
    (Lane.left (h20_13 s)
      (Lane.forward s (z:=0) e20_01.flip))

end
end MIPStar.Connes.Phase3Gap.LaneSaber
