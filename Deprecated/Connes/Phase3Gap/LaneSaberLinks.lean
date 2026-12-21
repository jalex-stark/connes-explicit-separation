import Connes.Phase3Gap.LaneSaberLinks
import Deprecated.Connes.Phase3Gap.LaneSaberHits

/-! Declarations formerly in `Connes.Phase3Gap.LaneSaberLinks` that no main theorem uses. -/

/-! Same Saber table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.LaneSaber
open Square Win Saber
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem r6_01 : s.Rep ε 85 6 1 0 (letters s 1) :=
  (h5_01 s).flip

theorem r20_02 : s.Rep ε 56 20 2 0 (letters s 12) :=
  (h21_02 s).flip

theorem r23_02 : s.Rep ε 67 23 2 0 (letters s 3) :=
  (h7_02 s).flip

theorem r25_02 : s.Rep ε 28 25 0 2 (letters s 7) :=
  (h10_02 s)

theorem r18_03 : s.Rep ε 96 18 3 0 (letters s 17) :=
  (h19_03 s).flip

theorem r17_03 : s.Rep ε 42 17 3 0 (letters s 8) :=
  (h11_03 s).flip

theorem r11_03 : s.Rep ε 28 11 0 3 (letters s 10) :=
  (h13_03 s)

theorem r15_12 : s.Rep ε 92 15 1 2 (letters s 2) :=
  (h6_12 s)

theorem r27_13 : s.Rep ε 96 27 3 1 (letters s 5) :=
  (h26_13 s).flip

theorem r4_23 : s.Rep ε 100 4 2 3 (letters s 14) :=
  (h45_23 s)

theorem r7_23 : s.Rep ε 43 7 2 3 (letters s 18) :=
  (h32_23 s)

theorem r3_01 : s.Rep ε 48 3 1 0 (letters s 16) :=
  Lane.left (h17_01 s).flip
      (Lane.forward s (z:=1) e17_12)

theorem r9_01 : s.Rep ε 42 9 0 1 (letters s 10) :=
  Lane.right (h13_01 s)
      (Lane.forward s (z:=2) e13_13)

theorem r24_02 : s.Rep ε 104 24 2 0 (letters s 0) :=
  Lane.continueRep (r14_03 s) (h4_03 s).flip
    (Lane.left (h4_02 s).flip
      (Lane.forward s (z:=0) e4_23))

theorem r16_12 : s.Rep ε 43 16 1 2 (letters s 7) :=
  Lane.left (h10_12 s)
      (Lane.forward s (z:=0) e10_01.flip)

theorem r26_13 : s.Rep ε 141 26 3 1 (letters s 8) :=
  Lane.continueRep (r17_03 s) (h39_03 s).flip
    (Lane.right (h39_13 s).flip
      (Lane.forward s (z:=0) e39_01.flip))

theorem r5_23 : s.Rep ε 47 5 2 3 (letters s 6) :=
  Lane.left (h9_23 s)
      (Lane.forward s (z:=1) e9_12.flip)

end
end MIPStar.Connes.Phase3Gap.LaneSaber
