import Connes.Phase3Gap.LaneBraidLinks
import Deprecated.Connes.Phase3Gap.LaneBraidHits

/-! Declarations formerly in `Connes.Phase3Gap.LaneBraidLinks` that no main theorem uses. -/

/-! Same Braid.Frame table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.LaneBraid
open Square Win Braid.Frame
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem r3_01 : s.Rep ε 96 3 1 0 (letters s 17) :=
  (h21_01 s).flip

theorem r5_01 : s.Rep ε 28 5 1 0 (letters s 10) :=
  (h15_01 s).flip

theorem r10_01 : s.Rep ε 28 10 0 1 (letters s 2) :=
  (h7_01 s)

theorem r29_02 : s.Rep ε 96 29 0 2 (letters s 14) :=
  (h46_02 s)

theorem r14_03 : s.Rep ε 34 14 0 3 (letters s 8) :=
  (h13_03 s)

theorem r18_12 : s.Rep ε 54 18 1 2 (letters s 7) :=
  (h12_12 s)

theorem r22_13 : s.Rep ε 67 22 3 1 (letters s 13) :=
  (h17_13 s).flip

theorem r30_13 : s.Rep ε 33 30 3 1 (letters s 6) :=
  (h11_13 s).flip

theorem r27_13 : s.Rep ε 67 27 3 1 (letters s 3) :=
  (h8_13 s).flip

theorem r7_01 : s.Rep ε 48 7 1 0 (letters s 5) :=
  Lane.left (h10_01 s).flip
      (Lane.forward s (z:=1) e10_12)

theorem r11_01 : s.Rep ε 38 11 0 1 (letters s 6) :=
  Lane.left (h11_01 s)
      (Lane.back s (z:=1) e11_03)

theorem r13_03 : s.Rep ε 98 13 3 0 (letters s 16) :=
  Lane.continueRep (r21_02 s) (h20_02 s).flip
    (Lane.left (h20_03 s).flip
      (Lane.forward s (z:=0) e20_23.flip))

theorem r19_03 : s.Rep ε 42 19 3 0 (letters s 10) :=
  Lane.left (h15_03 s).flip
      (Lane.forward s (z:=2) e15_13.flip)

theorem r16_12 : s.Rep ε 37 16 2 1 (letters s 2) :=
  Lane.left (h7_12 s).flip
      (Lane.forward s (z:=2) e7_02.flip)

theorem r21_13 : s.Rep ε 107 21 3 1 (letters s 16) :=
  Lane.continueRep (r21_02 s) (h20_02 s).flip
    (Lane.two (h20_13 s).flip
      (Lane.forward s (z:=0) e20_23) (Lane.forward s (z:=0) e20_01.flip))

theorem r24_13 : s.Rep ε 111 24 1 3 (letters s 8) :=
  Lane.continueRep (r14_03 s) (h40_03 s)
    (Lane.left (h40_13 s)
      (Lane.forward s (z:=0) e40_01.flip))

theorem r4_23 : s.Rep ε 43 4 2 3 (letters s 11) :=
  Lane.right (h16_23 s)
      (Lane.forward s (z:=1) e16_03.flip)

end
end MIPStar.Connes.Phase3Gap.LaneBraid
