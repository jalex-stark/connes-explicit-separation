import Connes.SaberEdges
import Deprecated.Connes.FocusWitness

/-! Same Saber table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.FlowSaber
open Square Win Saber
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem c5_01 : s.Cross 100 5 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e9_01 e9_13.flip
      (s.first 1 0 3) e9_03)
    (Attempt.via_one (by decide) e9_01.flip e9_02.flip
      (s.first 1 1 2) e9_12)

theorem c7_01 : s.Cross 100 7 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e8_01 e8_12.flip
      (s.first 2 0 2) e8_02)
    (Attempt.via_one (by decide) e8_01.flip e8_03.flip
      (s.first 2 1 3) e8_13)

theorem c8_01 : s.Cross 100 8 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e12_01 e12_12.flip
      (s.first 2 0 2) e12_02)
    (Attempt.via_one (by decide) e12_01.flip e12_03.flip
      (s.first 2 1 3) e12_13)

theorem c9_01 : s.Cross 100 9 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e13_01 e13_12.flip
      (s.first 2 0 2) e13_02)
    (Attempt.via_one (by decide) e13_01.flip e13_03.flip
      (s.first 2 1 3) e13_13)

theorem c19_02 : s.Cross 100 19 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e17_02 e17_23.flip
      (s.first 1 0 3) e17_03)
    (Attempt.via_one (by decide) e17_02.flip e17_01.flip
      (s.first 1 2 1) e17_12.flip)

theorem c21_02 : s.Cross 100 21 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e9_02 e9_23.flip
      (s.first 1 0 3) e9_03)
    (Attempt.via_one (by decide) e9_02.flip e9_01.flip
      (s.first 1 2 1) e9_12.flip)

theorem c25_02 : s.Cross 100 25 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e10_02 e10_12
      (s.first 0 0 1) e10_01)
    (Attempt.via_one (by decide) e10_02.flip e10_03.flip
      (s.first 0 2 3) e10_23)

theorem c14_03 : s.Cross 100 14 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e4_03 e4_13
      (s.first 0 0 1) e4_01)
    (Attempt.via_one (by decide) e4_03.flip e4_02.flip
      (s.first 0 3 2) e4_23.flip)

theorem c13_03 : s.Cross 100 13 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e20_03 e20_13
      (s.first 0 0 1) e20_01)
    (Attempt.via_one (by decide) e8_03.flip e8_01.flip
      (s.first 2 3 1) e8_13.flip)

theorem c12_03 : s.Cross 100 12 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e12_03 e12_23
      (s.first 2 0 2) e12_02)
    (Attempt.via_one (by decide) e12_03.flip e12_01.flip
      (s.first 2 3 1) e12_13.flip)

theorem c11_03 : s.Cross 100 11 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e13_03 e13_23
      (s.first 2 0 2) e13_02)
    (Attempt.via_one (by decide) e13_03.flip e13_01.flip
      (s.first 2 3 1) e13_13.flip)

theorem c11_12 : s.Cross 100 11 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e13_12 e13_23.flip
      (s.first 2 1 3) e13_13)
    (Attempt.via_one (by decide) e13_12.flip e13_01
      (s.first 2 2 0) e13_02.flip)

theorem c12_12 : s.Cross 100 12 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e12_12 e12_23.flip
      (s.first 2 1 3) e12_13)
    (Attempt.via_one (by decide) e12_12.flip e12_01
      (s.first 2 2 0) e12_02.flip)

theorem c13_12 : s.Cross 100 13 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e20_12 e20_02
      (s.first 0 1 0) e20_01.flip)
    (Attempt.via_one (by decide) e8_12.flip e8_01
      (s.first 2 2 0) e8_02.flip)

theorem c21_13 : s.Cross 100 21 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e9_13 e9_23
      (s.first 1 1 2) e9_12)
    (Attempt.via_one (by decide) e9_13.flip e9_01
      (s.first 1 3 0) e9_03.flip)

theorem c5_23 : s.Cross 100 5 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e9_23 e9_13
      (s.first 1 2 1) e9_12.flip)
    (Attempt.via_one (by decide) e9_23.flip e9_02
      (s.first 1 3 0) e9_03.flip)

theorem c8_23 : s.Cross 100 8 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e12_23 e12_03
      (s.first 2 2 0) e12_02.flip)
    (Attempt.via_one (by decide) e12_23.flip e12_12
      (s.first 2 3 1) e12_13.flip)

theorem c9_23 : s.Cross 100 9 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e13_23 e13_03
      (s.first 2 2 0) e13_02.flip)
    (Attempt.via_one (by decide) e13_23.flip e13_12
      (s.first 2 3 1) e13_13.flip)

theorem c3_01 : s.Cross 160 3 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e17_01 e17_12.flip
      (c19_02 s) e17_02)
    (Attempt.via_one (by decide) e17_01.flip e17_02.flip
      (s.first 1 1 2) e17_12)

theorem c22_02 : s.Cross 160 22 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e20_02 e20_12
      (s.first 0 0 1) e20_01)
    (Attempt.via_one (by decide) e20_02.flip e20_01.flip
      (c13_12 s).flip e20_12.flip)

theorem c24_02 : s.Cross 160 24 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e4_02 e4_23.flip
      (c14_03 s) e4_03)
    (Attempt.via_one (by decide) e4_02.flip e4_03.flip
      (s.first 0 2 3) e4_23)

theorem c16_03 : s.Cross 160 16 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e10_03 e10_23
      (c25_02 s) e10_02)
    (Attempt.via_one (by decide) e10_03.flip e10_02.flip
      (s.first 0 3 2) e10_23.flip)

theorem c16_12 : s.Cross 160 16 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e10_12 e10_02
      (s.first 0 1 0) e10_01.flip)
    (Attempt.via_one (by decide) e10_12.flip e10_01
      (c25_02 s).flip e10_02.flip)

theorem c24_13 : s.Cross 160 24 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e4_13 e4_03
      (s.first 0 1 0) e4_01.flip)
    (Attempt.via_one (by decide) e4_13.flip e4_01
      (c14_03 s).flip e4_03.flip)

theorem c22_13 : s.Cross 160 22 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e20_13 e20_03
      (s.first 0 1 0) e20_01.flip)
    (Attempt.via_one (by decide) e20_13.flip e20_01
      (c13_03 s).flip e20_03.flip)

theorem c3_23 : s.Cross 160 3 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e17_23 e17_03
      (c19_02 s).flip e17_02.flip)
    (Attempt.via_one (by decide) e17_23.flip e17_02
      (s.first 1 3 0) e17_03.flip)

theorem c25_13 : s.Cross 220 25 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e42_13 e42_03
      (c5_01 s).flip e42_01.flip)
    (Attempt.via_one (by decide) e42_13.flip e42_12.flip
      (c5_23 s).flip e42_23.flip)

theorem c7_23 : s.Cross 220 7 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e33_23 e33_13
      (c13_12 s).flip e33_12.flip)
    (Attempt.via_one (by decide) e33_23.flip e33_02
      (c13_03 s).flip e33_03.flip)

theorem c14_12 : s.Cross 300 14 1 2 := Attempt.joint
    (Attempt.via_two (by decide) e3_12 e3_02
      (s.first 2 1 3) e3_13
      (c14_03 s).flip e3_03.flip)
    (Attempt.via_two (by decide) e3_12.flip e3_13.flip
      (s.first 2 2 0) e3_02.flip
      (c14_03 s) e3_03)

theorem c19_13 : s.Cross 300 19 1 3 := Attempt.joint
    (Attempt.via_two (by decide) e18_13 e18_23
      (s.first 0 1 0) e18_01.flip
      (c19_02 s) e18_02)
    (Attempt.via_two (by decide) e18_13.flip e18_01
      (s.first 0 3 2) e18_23.flip
      (c19_02 s).flip e18_02.flip)

theorem c27_02 : s.Cross 340 27 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e33_02 e33_23.flip
      (c13_03 s) e33_03)
    (Attempt.via_one (by decide) e33_02.flip e33_03.flip
      (c7_23 s) e33_23)

theorem c20_13 : s.Cross 340 20 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e33_13 e33_23
      (c13_12 s) e33_12)
    (Attempt.via_one (by decide) e33_13.flip e33_12.flip
      (c7_23 s).flip e33_23.flip)

theorem c20_02 : s.Cross 500 20 0 2 := Attempt.joint
    (Attempt.via_two (by decide) e36_02 e36_23.flip
      (c9_01 s) e36_01
      (c20_13 s) e36_13)
    (Attempt.via_one (by decide) e21_02.flip e21_01.flip
      (s.first 1 2 1) e21_12.flip)

theorem c23_02 : s.Cross 540 23 0 2 := Attempt.joint
    (Attempt.via_two (by decide) e23_02 e23_12
      (c11_03 s) e23_03
      (c22_13 s).flip e23_13.flip)
    (Attempt.via_two (by decide) e23_02.flip e23_03.flip
      (c11_12 s).flip e23_12.flip
      (c22_13 s) e23_13)

theorem c28_02 : s.Cross 540 28 0 2 := Attempt.joint
    (Attempt.via_two (by decide) e24_02 e24_12
      (c11_03 s) e24_03
      (c24_13 s).flip e24_13.flip)
    (Attempt.via_two (by decide) e24_02.flip e24_03.flip
      (c11_12 s).flip e24_12.flip
      (c24_13 s) e24_13)

theorem c23_13 : s.Cross 540 23 1 3 := Attempt.joint
    (Attempt.via_two (by decide) e22_13 e22_23
      (c9_01 s).flip e22_01.flip
      (c24_02 s) e22_02)
    (Attempt.via_two (by decide) e22_13.flip e22_01
      (c9_23 s).flip e22_23.flip
      (c24_02 s).flip e22_02.flip)

theorem c4_01 : s.Cross 560 4 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e21_01 e21_12.flip
      (c20_02 s) e21_02)
    (Attempt.via_one (by decide) e21_01.flip e21_02.flip
      (s.first 1 1 2) e21_12)

theorem c18_03 : s.Cross 940 18 0 3 := Attempt.joint
    (Attempt.via_two (by decide) e30_03 e30_13
      (c24_02 s) e30_02
      (c14_12 s).flip e30_12.flip)
    (Attempt.via_two (by decide) e30_03.flip e30_02.flip
      (c24_13 s).flip e30_13.flip
      (c14_12 s) e30_12)

theorem c28_13 : s.Cross 1180 28 1 3 := Attempt.joint
    (Attempt.via_two (by decide) e15_13 e15_03
      (s.first 1 1 2) e15_12
      (c28_02 s).flip e15_02.flip)
    (Attempt.via_two (by decide) e15_13.flip e15_12.flip
      (s.first 1 3 0) e15_03.flip
      (c28_02 s) e15_02)

theorem c4_23 : s.Cross 1520 4 2 3 := Attempt.joint
    (Attempt.via_two (by decide) e46_23 e46_13
      (s.first 2 2 0) e46_02.flip
      (c4_01 s) e46_01)
    (Attempt.via_two (by decide) e46_23.flip e46_02
      (c20_13 s).flip e46_13.flip
      (c4_01 s).flip e46_01.flip)

theorem c10_12 : s.Cross 1940 10 1 2 := Attempt.joint
    (Attempt.via_two (by decide) e48_12 e48_02
      (c28_13 s) e48_13
      (c12_03 s).flip e48_03.flip)
    (Attempt.via_two (by decide) e48_12.flip e48_13.flip
      (c28_02 s).flip e48_02.flip
      (c12_03 s) e48_03)

theorem c18_12 : s.Cross 1980 18 1 2 := Attempt.joint
    (Attempt.via_two (by decide) e19_12 e19_02
      (s.first 2 1 3) e19_13
      (c18_03 s).flip e19_03.flip)
    (Attempt.via_two (by decide) e19_12.flip e19_13.flip
      (s.first 2 2 0) e19_02.flip
      (c18_03 s) e19_03)

theorem c27_13 : s.Cross 2780 27 1 3 := Attempt.joint
    (Attempt.via_two (by decide) e45_13 e45_23
      (c4_01 s).flip e45_01.flip
      (c27_02 s) e45_02)
    (Attempt.via_two (by decide) e45_13.flip e45_01
      (c4_23 s).flip e45_23.flip
      (c27_02 s).flip e45_02.flip)

theorem c6_01 : s.Cross 3260 6 0 1 := Attempt.joint
    (Attempt.via_two (by decide) e31_01 e31_12.flip
      (c18_03 s) e31_03
      (c3_23 s).flip e31_23.flip)
    (Attempt.via_two (by decide) e31_01.flip e31_03.flip
      (c18_12 s) e31_12
      (c3_23 s) e31_23)

theorem c10_03 : s.Cross 3980 10 0 3 := Attempt.joint
    (Attempt.via_two (by decide) e16_03 e16_13
      (s.first 2 0 2) e16_02
      (c10_12 s).flip e16_12.flip)
    (Attempt.via_two (by decide) e16_03.flip e16_02.flip
      (s.first 2 3 1) e16_13.flip
      (c10_12 s) e16_12)

theorem c6_23 : s.Cross 6620 6 2 3 := Attempt.joint
    (Attempt.via_two (by decide) e5_23 e5_13
      (s.first 2 2 0) e5_02.flip
      (c6_01 s) e5_01)
    (Attempt.via_two (by decide) e5_23.flip e5_02
      (s.first 2 3 1) e5_13.flip
      (c6_01 s).flip e5_01.flip)

theorem c26_02 : s.Cross 6680 26 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e39_02 e39_12
      (s.first 0 0 1) e39_01)
    (Attempt.via_one (by decide) e39_02.flip e39_03.flip
      (c6_23 s) e39_23)

theorem c17_03 : s.Cross 6680 17 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e39_03 e39_13
      (s.first 0 0 1) e39_01)
    (Attempt.via_one (by decide) e39_03.flip e39_02.flip
      (c6_23 s).flip e39_23.flip)

theorem c17_12 : s.Cross 6680 17 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e39_12 e39_02
      (s.first 0 1 0) e39_01.flip)
    (Attempt.via_one (by decide) e39_12.flip e39_13.flip
      (c6_23 s) e39_23)

theorem c26_13 : s.Cross 6680 26 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e39_13 e39_03
      (s.first 0 1 0) e39_01.flip)
    (Attempt.via_one (by decide) e39_13.flip e39_12.flip
      (c6_23 s).flip e39_23.flip)

theorem c15_12 : s.Cross 13700 15 1 2 := Attempt.joint
    (Attempt.via_two (by decide) e41_12 e41_02
      (c26_13 s) e41_13
      (c16_03 s).flip e41_03.flip)
    (Attempt.via_two (by decide) e41_12.flip e41_13.flip
      (c26_02 s).flip e41_02.flip
      (c16_03 s) e41_03)

theorem c15_03 : s.Cross 27500 15 0 3 := Attempt.joint
    (Attempt.via_two (by decide) e6_03 e6_13
      (s.first 2 0 2) e6_02
      (c15_12 s).flip e6_12.flip)
    (Attempt.via_two (by decide) e6_03.flip e6_02.flip
      (s.first 2 3 1) e6_13.flip
      (c15_12 s) e6_12)

end
end MIPStar.Connes.Phase3Gap.FlowSaber
