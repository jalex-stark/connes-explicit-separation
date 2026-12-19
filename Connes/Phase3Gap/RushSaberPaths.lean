import Connes.SaberEdges
import Connes.Phase3Gap.QuickLink

/-! Same Saber table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.RushSaber
open Square Win Saber
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem c5_01 : s.Cross 24 5 0 1 := Quick.joint
    (Quick.via_one (by decide) e9_01 e9_13.flip
      (Quick.first s 1 0 3) e9_03)
    (Quick.via_one (by decide) e9_01.flip e9_02.flip
      (Quick.first s 1 1 2) e9_12)
    (by decide) (by decide)

theorem c7_01 : s.Cross 24 7 0 1 := Quick.joint
    (Quick.via_one (by decide) e8_01 e8_12.flip
      (Quick.first s 2 0 2) e8_02)
    (Quick.via_one (by decide) e8_01.flip e8_03.flip
      (Quick.first s 2 1 3) e8_13)
    (by decide) (by decide)

theorem c8_01 : s.Cross 24 8 0 1 := Quick.joint
    (Quick.via_one (by decide) e12_01 e12_12.flip
      (Quick.first s 2 0 2) e12_02)
    (Quick.via_one (by decide) e12_01.flip e12_03.flip
      (Quick.first s 2 1 3) e12_13)
    (by decide) (by decide)

theorem c9_01 : s.Cross 24 9 0 1 := Quick.joint
    (Quick.via_one (by decide) e13_01 e13_12.flip
      (Quick.first s 2 0 2) e13_02)
    (Quick.via_one (by decide) e13_01.flip e13_03.flip
      (Quick.first s 2 1 3) e13_13)
    (by decide) (by decide)

theorem c19_02 : s.Cross 24 19 0 2 := Quick.joint
    (Quick.via_one (by decide) e17_02 e17_23.flip
      (Quick.first s 1 0 3) e17_03)
    (Quick.via_one (by decide) e17_02.flip e17_01.flip
      (Quick.first s 1 2 1) e17_12.flip)
    (by decide) (by decide)

theorem c21_02 : s.Cross 24 21 0 2 := Quick.joint
    (Quick.via_one (by decide) e9_02 e9_23.flip
      (Quick.first s 1 0 3) e9_03)
    (Quick.via_one (by decide) e9_02.flip e9_01.flip
      (Quick.first s 1 2 1) e9_12.flip)
    (by decide) (by decide)

theorem c25_02 : s.Cross 24 25 0 2 := Quick.joint
    (Quick.via_one (by decide) e10_02 e10_12
      (Quick.first s 0 0 1) e10_01)
    (Quick.via_one (by decide) e10_02.flip e10_03.flip
      (Quick.first s 0 2 3) e10_23)
    (by decide) (by decide)

theorem c14_03 : s.Cross 24 14 0 3 := Quick.joint
    (Quick.via_one (by decide) e4_03 e4_13
      (Quick.first s 0 0 1) e4_01)
    (Quick.via_one (by decide) e4_03.flip e4_02.flip
      (Quick.first s 0 3 2) e4_23.flip)
    (by decide) (by decide)

theorem c13_03 : s.Cross 24 13 0 3 := Quick.joint
    (Quick.via_one (by decide) e20_03 e20_13
      (Quick.first s 0 0 1) e20_01)
    (Quick.via_one (by decide) e8_03.flip e8_01.flip
      (Quick.first s 2 3 1) e8_13.flip)
    (by decide) (by decide)

theorem c12_03 : s.Cross 24 12 0 3 := Quick.joint
    (Quick.via_one (by decide) e12_03 e12_23
      (Quick.first s 2 0 2) e12_02)
    (Quick.via_one (by decide) e12_03.flip e12_01.flip
      (Quick.first s 2 3 1) e12_13.flip)
    (by decide) (by decide)

theorem c11_03 : s.Cross 24 11 0 3 := Quick.joint
    (Quick.via_one (by decide) e13_03 e13_23
      (Quick.first s 2 0 2) e13_02)
    (Quick.via_one (by decide) e13_03.flip e13_01.flip
      (Quick.first s 2 3 1) e13_13.flip)
    (by decide) (by decide)

theorem c11_12 : s.Cross 24 11 1 2 := Quick.joint
    (Quick.via_one (by decide) e13_12 e13_23.flip
      (Quick.first s 2 1 3) e13_13)
    (Quick.via_one (by decide) e13_12.flip e13_01
      (Quick.first s 2 2 0) e13_02.flip)
    (by decide) (by decide)

theorem c12_12 : s.Cross 24 12 1 2 := Quick.joint
    (Quick.via_one (by decide) e12_12 e12_23.flip
      (Quick.first s 2 1 3) e12_13)
    (Quick.via_one (by decide) e12_12.flip e12_01
      (Quick.first s 2 2 0) e12_02.flip)
    (by decide) (by decide)

theorem c13_12 : s.Cross 24 13 1 2 := Quick.joint
    (Quick.via_one (by decide) e20_12 e20_02
      (Quick.first s 0 1 0) e20_01.flip)
    (Quick.via_one (by decide) e8_12.flip e8_01
      (Quick.first s 2 2 0) e8_02.flip)
    (by decide) (by decide)

theorem c21_13 : s.Cross 24 21 1 3 := Quick.joint
    (Quick.via_one (by decide) e9_13 e9_23
      (Quick.first s 1 1 2) e9_12)
    (Quick.via_one (by decide) e9_13.flip e9_01
      (Quick.first s 1 3 0) e9_03.flip)
    (by decide) (by decide)

theorem c5_23 : s.Cross 24 5 2 3 := Quick.joint
    (Quick.via_one (by decide) e9_23 e9_13
      (Quick.first s 1 2 1) e9_12.flip)
    (Quick.via_one (by decide) e9_23.flip e9_02
      (Quick.first s 1 3 0) e9_03.flip)
    (by decide) (by decide)

theorem c8_23 : s.Cross 24 8 2 3 := Quick.joint
    (Quick.via_one (by decide) e12_23 e12_03
      (Quick.first s 2 2 0) e12_02.flip)
    (Quick.via_one (by decide) e12_23.flip e12_12
      (Quick.first s 2 3 1) e12_13.flip)
    (by decide) (by decide)

theorem c9_23 : s.Cross 24 9 2 3 := Quick.joint
    (Quick.via_one (by decide) e13_23 e13_03
      (Quick.first s 2 2 0) e13_02.flip)
    (Quick.via_one (by decide) e13_23.flip e13_12
      (Quick.first s 2 3 1) e13_13.flip)
    (by decide) (by decide)

theorem c3_01 : s.Cross 36 3 0 1 := Quick.joint
    (Quick.via_one (by decide) e17_01 e17_12.flip
      (c19_02 s) e17_02)
    (Quick.via_one (by decide) e17_01.flip e17_02.flip
      (Quick.first s 1 1 2) e17_12)
    (by decide) (by decide)

theorem c22_02 : s.Cross 36 22 0 2 := Quick.joint
    (Quick.via_one (by decide) e20_02 e20_12
      (Quick.first s 0 0 1) e20_01)
    (Quick.via_one (by decide) e20_02.flip e20_01.flip
      (c13_12 s).flip e20_12.flip)
    (by decide) (by decide)

theorem c24_02 : s.Cross 36 24 0 2 := Quick.joint
    (Quick.via_one (by decide) e4_02 e4_23.flip
      (c14_03 s) e4_03)
    (Quick.via_one (by decide) e4_02.flip e4_03.flip
      (Quick.first s 0 2 3) e4_23)
    (by decide) (by decide)

theorem c16_03 : s.Cross 36 16 0 3 := Quick.joint
    (Quick.via_one (by decide) e10_03 e10_23
      (c25_02 s) e10_02)
    (Quick.via_one (by decide) e10_03.flip e10_02.flip
      (Quick.first s 0 3 2) e10_23.flip)
    (by decide) (by decide)

theorem c16_12 : s.Cross 36 16 1 2 := Quick.joint
    (Quick.via_one (by decide) e10_12 e10_02
      (Quick.first s 0 1 0) e10_01.flip)
    (Quick.via_one (by decide) e10_12.flip e10_01
      (c25_02 s).flip e10_02.flip)
    (by decide) (by decide)

theorem c24_13 : s.Cross 36 24 1 3 := Quick.joint
    (Quick.via_one (by decide) e4_13 e4_03
      (Quick.first s 0 1 0) e4_01.flip)
    (Quick.via_one (by decide) e4_13.flip e4_01
      (c14_03 s).flip e4_03.flip)
    (by decide) (by decide)

theorem c22_13 : s.Cross 36 22 1 3 := Quick.joint
    (Quick.via_one (by decide) e20_13 e20_03
      (Quick.first s 0 1 0) e20_01.flip)
    (Quick.via_one (by decide) e20_13.flip e20_01
      (c13_03 s).flip e20_03.flip)
    (by decide) (by decide)

theorem c3_23 : s.Cross 36 3 2 3 := Quick.joint
    (Quick.via_one (by decide) e17_23 e17_03
      (c19_02 s).flip e17_02.flip)
    (Quick.via_one (by decide) e17_23.flip e17_02
      (Quick.first s 1 3 0) e17_03.flip)
    (by decide) (by decide)

theorem c25_13 : s.Cross 44 25 1 3 := Quick.joint
    (Quick.via_one (by decide) e42_13 e42_03
      (c5_01 s).flip e42_01.flip)
    (Quick.via_one (by decide) e42_13.flip e42_12.flip
      (c5_23 s).flip e42_23.flip)
    (by decide) (by decide)

theorem c7_23 : s.Cross 44 7 2 3 := Quick.joint
    (Quick.via_one (by decide) e33_23 e33_13
      (c13_12 s).flip e33_12.flip)
    (Quick.via_one (by decide) e33_23.flip e33_02
      (c13_03 s).flip e33_03.flip)
    (by decide) (by decide)

theorem c14_12 : s.Cross 58 14 1 2 := Quick.joint
    (Quick.via_two (by decide) e3_12 e3_02
      (Quick.first s 2 1 3) e3_13
      (c14_03 s).flip e3_03.flip)
    (Quick.via_two (by decide) e3_12.flip e3_13.flip
      (Quick.first s 2 2 0) e3_02.flip
      (c14_03 s) e3_03)
    (by decide) (by decide)

theorem c19_13 : s.Cross 58 19 1 3 := Quick.joint
    (Quick.via_two (by decide) e18_13 e18_23
      (Quick.first s 0 1 0) e18_01.flip
      (c19_02 s) e18_02)
    (Quick.via_two (by decide) e18_13.flip e18_01
      (Quick.first s 0 3 2) e18_23.flip
      (c19_02 s).flip e18_02.flip)
    (by decide) (by decide)

theorem c27_02 : s.Cross 60 27 0 2 := Quick.joint
    (Quick.via_one (by decide) e33_02 e33_23.flip
      (c13_03 s) e33_03)
    (Quick.via_one (by decide) e33_02.flip e33_03.flip
      (c7_23 s) e33_23)
    (by decide) (by decide)

theorem c20_13 : s.Cross 60 20 1 3 := Quick.joint
    (Quick.via_one (by decide) e33_13 e33_23
      (c13_12 s) e33_12)
    (Quick.via_one (by decide) e33_13.flip e33_12.flip
      (c7_23 s).flip e33_23.flip)
    (by decide) (by decide)

theorem c20_02 : s.Cross 93 20 0 2 := Quick.joint
    (Quick.via_two (by decide) e36_02 e36_23.flip
      (c9_01 s) e36_01
      (c20_13 s) e36_13)
    (Quick.via_one (by decide) e21_02.flip e21_01.flip
      (Quick.first s 1 2 1) e21_12.flip)
    (by decide) (by decide)

theorem c23_02 : s.Cross 95 23 0 2 := Quick.joint
    (Quick.via_two (by decide) e23_02 e23_12
      (c11_03 s) e23_03
      (c22_13 s).flip e23_13.flip)
    (Quick.via_two (by decide) e23_02.flip e23_03.flip
      (c11_12 s).flip e23_12.flip
      (c22_13 s) e23_13)
    (by decide) (by decide)

theorem c28_02 : s.Cross 95 28 0 2 := Quick.joint
    (Quick.via_two (by decide) e24_02 e24_12
      (c11_03 s) e24_03
      (c24_13 s).flip e24_13.flip)
    (Quick.via_two (by decide) e24_02.flip e24_03.flip
      (c11_12 s).flip e24_12.flip
      (c24_13 s) e24_13)
    (by decide) (by decide)

theorem c23_13 : s.Cross 95 23 1 3 := Quick.joint
    (Quick.via_two (by decide) e22_13 e22_23
      (c9_01 s).flip e22_01.flip
      (c24_02 s) e22_02)
    (Quick.via_two (by decide) e22_13.flip e22_01
      (c9_23 s).flip e22_23.flip
      (c24_02 s).flip e22_02.flip)
    (by decide) (by decide)

theorem c4_01 : s.Cross 102 4 0 1 := Quick.joint
    (Quick.via_one (by decide) e21_01 e21_12.flip
      (c20_02 s) e21_02)
    (Quick.via_one (by decide) e21_01.flip e21_02.flip
      (Quick.first s 1 1 2) e21_12)
    (by decide) (by decide)

theorem c18_03 : s.Cross 143 18 0 3 := Quick.joint
    (Quick.via_two (by decide) e30_03 e30_13
      (c24_02 s) e30_02
      (c14_12 s).flip e30_12.flip)
    (Quick.via_two (by decide) e30_03.flip e30_02.flip
      (c24_13 s).flip e30_13.flip
      (c14_12 s) e30_12)
    (by decide) (by decide)

theorem c28_13 : s.Cross 159 28 1 3 := Quick.joint
    (Quick.via_two (by decide) e15_13 e15_03
      (Quick.first s 1 1 2) e15_12
      (c28_02 s).flip e15_02.flip)
    (Quick.via_two (by decide) e15_13.flip e15_12.flip
      (Quick.first s 1 3 0) e15_03.flip
      (c28_02 s) e15_02)
    (by decide) (by decide)

theorem c4_23 : s.Cross 207 4 2 3 := Quick.joint
    (Quick.via_two (by decide) e46_23 e46_13
      (Quick.first s 2 2 0) e46_02.flip
      (c4_01 s) e46_01)
    (Quick.via_two (by decide) e46_23.flip e46_02
      (c20_13 s).flip e46_13.flip
      (c4_01 s).flip e46_01.flip)
    (by decide) (by decide)

theorem c10_12 : s.Cross 228 10 1 2 := Quick.joint
    (Quick.via_two (by decide) e48_12 e48_02
      (c28_13 s) e48_13
      (c12_03 s).flip e48_03.flip)
    (Quick.via_two (by decide) e48_12.flip e48_13.flip
      (c28_02 s).flip e48_02.flip
      (c12_03 s) e48_03)
    (by decide) (by decide)

theorem c18_12 : s.Cross 226 18 1 2 := Quick.joint
    (Quick.via_two (by decide) e19_12 e19_02
      (Quick.first s 2 1 3) e19_13
      (c18_03 s).flip e19_03.flip)
    (Quick.via_two (by decide) e19_12.flip e19_13.flip
      (Quick.first s 2 2 0) e19_02.flip
      (c18_03 s) e19_03)
    (by decide) (by decide)

theorem c27_13 : s.Cross 322 27 1 3 := Quick.joint
    (Quick.via_two (by decide) e45_13 e45_23
      (c4_01 s).flip e45_01.flip
      (c27_02 s) e45_02)
    (Quick.via_two (by decide) e45_13.flip e45_01
      (c4_23 s).flip e45_23.flip
      (c27_02 s).flip e45_02.flip)
    (by decide) (by decide)

theorem c6_01 : s.Cross 327 6 0 1 := Quick.joint
    (Quick.via_two (by decide) e31_01 e31_12.flip
      (c18_03 s) e31_03
      (c3_23 s).flip e31_23.flip)
    (Quick.via_two (by decide) e31_01.flip e31_03.flip
      (c18_12 s) e31_12
      (c3_23 s) e31_23)
    (by decide) (by decide)

theorem c10_03 : s.Cross 347 10 0 3 := Quick.joint
    (Quick.via_two (by decide) e16_03 e16_13
      (Quick.first s 2 0 2) e16_02
      (c10_12 s).flip e16_12.flip)
    (Quick.via_two (by decide) e16_03.flip e16_02.flip
      (Quick.first s 2 3 1) e16_13.flip
      (c10_12 s) e16_12)
    (by decide) (by decide)

theorem c6_23 : s.Cross 487 6 2 3 := Quick.joint
    (Quick.via_two (by decide) e5_23 e5_13
      (Quick.first s 2 2 0) e5_02.flip
      (c6_01 s) e5_01)
    (Quick.via_two (by decide) e5_23.flip e5_02
      (Quick.first s 2 3 1) e5_13.flip
      (c6_01 s).flip e5_01.flip)
    (by decide) (by decide)

theorem c26_02 : s.Cross 495 26 0 2 := Quick.joint
    (Quick.via_one (by decide) e39_02 e39_12
      (Quick.first s 0 0 1) e39_01)
    (Quick.via_one (by decide) e39_02.flip e39_03.flip
      (c6_23 s) e39_23)
    (by decide) (by decide)

theorem c17_03 : s.Cross 495 17 0 3 := Quick.joint
    (Quick.via_one (by decide) e39_03 e39_13
      (Quick.first s 0 0 1) e39_01)
    (Quick.via_one (by decide) e39_03.flip e39_02.flip
      (c6_23 s).flip e39_23.flip)
    (by decide) (by decide)

theorem c17_12 : s.Cross 495 17 1 2 := Quick.joint
    (Quick.via_one (by decide) e39_12 e39_02
      (Quick.first s 0 1 0) e39_01.flip)
    (Quick.via_one (by decide) e39_12.flip e39_13.flip
      (c6_23 s) e39_23)
    (by decide) (by decide)

theorem c26_13 : s.Cross 495 26 1 3 := Quick.joint
    (Quick.via_one (by decide) e39_13 e39_03
      (Quick.first s 0 1 0) e39_01.flip)
    (Quick.via_one (by decide) e39_13.flip e39_12.flip
      (c6_23 s).flip e39_23.flip)
    (by decide) (by decide)

theorem c15_12 : s.Cross 761 15 1 2 := Quick.joint
    (Quick.via_two (by decide) e41_12 e41_02
      (c26_13 s) e41_13
      (c16_03 s).flip e41_03.flip)
    (Quick.via_two (by decide) e41_12.flip e41_13.flip
      (c26_02 s).flip e41_02.flip
      (c16_03 s) e41_03)
    (by decide) (by decide)

theorem c15_03 : s.Cross 1100 15 0 3 := Quick.joint
    (Quick.via_two (by decide) e6_03 e6_13
      (Quick.first s 2 0 2) e6_02
      (c15_12 s).flip e6_12.flip)
    (Quick.via_two (by decide) e6_03.flip e6_02.flip
      (Quick.first s 2 3 1) e6_13.flip
      (c15_12 s) e6_12)
    (by decide) (by decide)

end
end MIPStar.Connes.Phase3Gap.RushSaber
