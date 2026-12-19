import Connes.Twine.FrameEdges
import Connes.Phase3Gap.QuickLink

/-! Same Twine.Frame table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Wing.RushWing
open Phase3Gap Square Win Twine.Frame
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem c3_01 : s.Cross 24 3 0 1 := Quick.joint
    (Quick.via_one (by decide) e22_01 e22_12.flip
      (Quick.first s 2 0 2) e22_02)
    (Quick.via_one (by decide) e22_01.flip e22_03.flip
      (Quick.first s 2 1 3) e22_13)
    (by decide) (by decide)

theorem c4_01 : s.Cross 24 4 0 1 := Quick.joint
    (Quick.via_one (by decide) e13_01 e13_13.flip
      (Quick.first s 1 0 3) e13_03)
    (Quick.via_one (by decide) e13_01.flip e13_02.flip
      (Quick.first s 1 1 2) e13_12)
    (by decide) (by decide)

theorem c5_01 : s.Cross 24 5 0 1 := Quick.joint
    (Quick.via_one (by decide) e12_01 e12_13.flip
      (Quick.first s 1 0 3) e12_03)
    (Quick.via_one (by decide) e12_01.flip e12_02.flip
      (Quick.first s 1 1 2) e12_12)
    (by decide) (by decide)

theorem c6_01 : s.Cross 24 6 0 1 := Quick.joint
    (Quick.via_one (by decide) e10_01 e10_13.flip
      (Quick.first s 1 0 3) e10_03)
    (Quick.via_one (by decide) e10_01.flip e10_02.flip
      (Quick.first s 1 1 2) e10_12)
    (by decide) (by decide)

theorem c25_02 : s.Cross 24 25 0 2 := Quick.joint
    (Quick.via_one (by decide) e12_02 e12_23.flip
      (Quick.first s 1 0 3) e12_03)
    (Quick.via_one (by decide) e12_02.flip e12_01.flip
      (Quick.first s 1 2 1) e12_12.flip)
    (by decide) (by decide)

theorem c26_02 : s.Cross 24 26 0 2 := Quick.joint
    (Quick.via_one (by decide) e10_02 e10_23.flip
      (Quick.first s 1 0 3) e10_03)
    (Quick.via_one (by decide) e10_02.flip e10_01.flip
      (Quick.first s 1 2 1) e10_12.flip)
    (by decide) (by decide)

theorem c21_03 : s.Cross 24 21 0 3 := Quick.joint
    (Quick.via_one (by decide) e22_03 e22_23
      (Quick.first s 2 0 2) e22_02)
    (Quick.via_one (by decide) e22_03.flip e22_01.flip
      (Quick.first s 2 3 1) e22_13.flip)
    (by decide) (by decide)

theorem c18_03 : s.Cross 24 18 0 3 := Quick.joint
    (Quick.via_one (by decide) e11_03 e11_23
      (Quick.first s 2 0 2) e11_02)
    (Quick.via_one (by decide) e11_03.flip e11_01.flip
      (Quick.first s 2 3 1) e11_13.flip)
    (by decide) (by decide)

theorem c17_03 : s.Cross 24 17 0 3 := Quick.joint
    (Quick.via_one (by decide) e9_03 e9_13
      (Quick.first s 0 0 1) e9_01)
    (Quick.via_one (by decide) e9_03.flip e9_02.flip
      (Quick.first s 0 3 2) e9_23.flip)
    (by decide) (by decide)

theorem c11_03 : s.Cross 24 11 0 3 := Quick.joint
    (Quick.via_one (by decide) e4_03 e4_23
      (Quick.first s 2 0 2) e4_02)
    (Quick.via_one (by decide) e4_03.flip e4_01.flip
      (Quick.first s 2 3 1) e4_13.flip)
    (by decide) (by decide)

theorem c13_12 : s.Cross 24 13 1 2 := Quick.joint
    (Quick.via_one (by decide) e16_12 e16_02
      (Quick.first s 0 1 0) e16_01.flip)
    (Quick.via_one (by decide) e16_12.flip e16_13.flip
      (Quick.first s 0 2 3) e16_23)
    (by decide) (by decide)

theorem c18_12 : s.Cross 24 18 1 2 := Quick.joint
    (Quick.via_one (by decide) e11_12 e11_23.flip
      (Quick.first s 2 1 3) e11_13)
    (Quick.via_one (by decide) e11_12.flip e11_01
      (Quick.first s 2 2 0) e11_02.flip)
    (by decide) (by decide)

theorem c21_12 : s.Cross 24 21 1 2 := Quick.joint
    (Quick.via_one (by decide) e22_12 e22_23.flip
      (Quick.first s 2 1 3) e22_13)
    (Quick.via_one (by decide) e22_12.flip e22_01
      (Quick.first s 2 2 0) e22_02.flip)
    (by decide) (by decide)

theorem c31_13 : s.Cross 24 31 1 3 := Quick.joint
    (Quick.via_one (by decide) e7_13 e7_03
      (Quick.first s 0 1 0) e7_01.flip)
    (Quick.via_one (by decide) e7_13.flip e7_12.flip
      (Quick.first s 0 3 2) e7_23.flip)
    (by decide) (by decide)

theorem c26_13 : s.Cross 24 26 1 3 := Quick.joint
    (Quick.via_one (by decide) e10_13 e10_23
      (Quick.first s 1 1 2) e10_12)
    (Quick.via_one (by decide) e10_13.flip e10_01
      (Quick.first s 1 3 0) e10_03.flip)
    (by decide) (by decide)

theorem c25_13 : s.Cross 24 25 1 3 := Quick.joint
    (Quick.via_one (by decide) e12_13 e12_23
      (Quick.first s 1 1 2) e12_12)
    (Quick.via_one (by decide) e12_13.flip e12_01
      (Quick.first s 1 3 0) e12_03.flip)
    (by decide) (by decide)

theorem c3_23 : s.Cross 24 3 2 3 := Quick.joint
    (Quick.via_one (by decide) e22_23 e22_03
      (Quick.first s 2 2 0) e22_02.flip)
    (Quick.via_one (by decide) e22_23.flip e22_12
      (Quick.first s 2 3 1) e22_13.flip)
    (by decide) (by decide)

theorem c9_23 : s.Cross 24 9 2 3 := Quick.joint
    (Quick.via_one (by decide) e20_23 e20_03
      (Quick.first s 2 2 0) e20_02.flip)
    (Quick.via_one (by decide) e20_23.flip e20_12
      (Quick.first s 2 3 1) e20_13.flip)
    (by decide) (by decide)

theorem c10_23 : s.Cross 24 10 2 3 := Quick.joint
    (Quick.via_one (by decide) e11_23 e11_03
      (Quick.first s 2 2 0) e11_02.flip)
    (Quick.via_one (by decide) e11_23.flip e11_12
      (Quick.first s 2 3 1) e11_13.flip)
    (by decide) (by decide)

theorem c6_23 : s.Cross 24 6 2 3 := Quick.joint
    (Quick.via_one (by decide) e10_23 e10_13
      (Quick.first s 1 2 1) e10_12.flip)
    (Quick.via_one (by decide) e10_23.flip e10_02
      (Quick.first s 1 3 0) e10_03.flip)
    (by decide) (by decide)

theorem c5_23 : s.Cross 24 5 2 3 := Quick.joint
    (Quick.via_one (by decide) e12_23 e12_13
      (Quick.first s 1 2 1) e12_12.flip)
    (Quick.via_one (by decide) e12_23.flip e12_02
      (Quick.first s 1 3 0) e12_03.flip)
    (by decide) (by decide)

theorem c7_01 : s.Cross 36 7 0 1 := Quick.joint
    (Quick.via_one (by decide) e4_01 e4_13.flip
      (c11_03 s) e4_03)
    (Quick.via_one (by decide) e4_01.flip e4_03.flip
      (Quick.first s 2 1 3) e4_13)
    (by decide) (by decide)

theorem c23_02 : s.Cross 36 23 0 2 := Quick.joint
    (Quick.via_one (by decide) e16_02 e16_12
      (Quick.first s 0 0 1) e16_01)
    (Quick.via_one (by decide) e16_02.flip e16_01.flip
      (c13_12 s).flip e16_12.flip)
    (by decide) (by decide)

theorem c24_02 : s.Cross 36 24 0 2 := Quick.joint
    (Quick.via_one (by decide) e13_02 e13_12
      (c4_01 s) e13_01)
    (Quick.via_one (by decide) e13_02.flip e13_01.flip
      (Quick.first s 1 2 1) e13_12.flip)
    (by decide) (by decide)

theorem c27_02 : s.Cross 36 27 0 2 := Quick.joint
    (Quick.via_one (by decide) e9_02 e9_23.flip
      (c17_03 s) e9_03)
    (Quick.via_one (by decide) e9_02.flip e9_03.flip
      (Quick.first s 0 2 3) e9_23)
    (by decide) (by decide)

theorem c19_03 : s.Cross 36 19 0 3 := Quick.joint
    (Quick.via_one (by decide) e20_03 e20_23
      (Quick.first s 2 0 2) e20_02)
    (Quick.via_one (by decide) e20_03.flip e20_02.flip
      (c9_23 s).flip e20_23.flip)
    (by decide) (by decide)

theorem c14_03 : s.Cross 36 14 0 3 := Quick.joint
    (Quick.via_one (by decide) e7_03 e7_13
      (Quick.first s 0 0 1) e7_01)
    (Quick.via_one (by decide) e7_03.flip e7_01.flip
      (c31_13 s).flip e7_13.flip)
    (by decide) (by decide)

theorem c14_12 : s.Cross 36 14 1 2 := Quick.joint
    (Quick.via_one (by decide) e7_12 e7_23.flip
      (c31_13 s) e7_13)
    (Quick.via_one (by decide) e7_12.flip e7_13.flip
      (Quick.first s 0 2 3) e7_23)
    (by decide) (by decide)

theorem c19_12 : s.Cross 36 19 1 2 := Quick.joint
    (Quick.via_one (by decide) e20_12 e20_23.flip
      (Quick.first s 2 1 3) e20_13)
    (Quick.via_one (by decide) e20_12.flip e20_13.flip
      (c9_23 s) e20_23)
    (by decide) (by decide)

theorem c23_13 : s.Cross 36 23 1 3 := Quick.joint
    (Quick.via_one (by decide) e16_13 e16_23
      (c13_12 s) e16_12)
    (Quick.via_one (by decide) e16_13.flip e16_12.flip
      (Quick.first s 0 3 2) e16_23.flip)
    (by decide) (by decide)

theorem c27_13 : s.Cross 36 27 1 3 := Quick.joint
    (Quick.via_one (by decide) e9_13 e9_03
      (Quick.first s 0 1 0) e9_01.flip)
    (Quick.via_one (by decide) e9_13.flip e9_01
      (c17_03 s).flip e9_03.flip)
    (by decide) (by decide)

theorem c24_13 : s.Cross 36 24 1 3 := Quick.joint
    (Quick.via_one (by decide) e13_13 e13_03
      (c4_01 s).flip e13_01.flip)
    (Quick.via_one (by decide) e13_13.flip e13_01
      (Quick.first s 1 3 0) e13_03.flip)
    (by decide) (by decide)

theorem c7_23 : s.Cross 36 7 2 3 := Quick.joint
    (Quick.via_one (by decide) e4_23 e4_03
      (Quick.first s 2 2 0) e4_02.flip)
    (Quick.via_one (by decide) e4_23.flip e4_02
      (c11_03 s).flip e4_03.flip)
    (by decide) (by decide)

theorem c17_12 : s.Cross 44 17 1 2 := Quick.joint
    (Quick.via_one (by decide) e45_12 e45_02
      (c3_01 s).flip e45_01.flip)
    (Quick.via_one (by decide) e45_12.flip e45_13.flip
      (c3_23 s) e45_23)
    (by decide) (by decide)

theorem c28_02 : s.Cross 58 28 0 2 := Quick.joint
    (Quick.via_two (by decide) e25_02 e25_23.flip
      (c4_01 s) e25_01
      (c31_13 s) e25_13)
    (Quick.via_one (by decide) e23_02.flip e23_03.flip
      (Quick.first s 0 2 3) e23_23)
    (by decide) (by decide)

theorem c9_01 : s.Cross 58 9 0 1 := Quick.joint
    (Quick.via_two (by decide) e19_01 e19_12.flip
      (Quick.first s 1 0 3) e19_03
      (c9_23 s).flip e19_23.flip)
    (Quick.via_two (by decide) e19_01.flip e19_03.flip
      (Quick.first s 1 1 2) e19_12
      (c9_23 s) e19_23)
    (by decide) (by decide)

theorem c13_03 : s.Cross 58 13 0 3 := Quick.joint
    (Quick.via_two (by decide) e15_03 e15_13
      (Quick.first s 2 0 2) e15_02
      (c13_12 s).flip e15_12.flip)
    (Quick.via_two (by decide) e15_03.flip e15_02.flip
      (Quick.first s 2 3 1) e15_13.flip
      (c13_12 s) e15_12)
    (by decide) (by decide)

theorem c15_12 : s.Cross 58 15 1 2 := Quick.joint
    (Quick.via_two (by decide) e3_12 e3_23.flip
      (Quick.first s 0 1 0) e3_01.flip
      (c11_03 s) e3_03)
    (Quick.via_two (by decide) e3_12.flip e3_01
      (Quick.first s 0 2 3) e3_23
      (c11_03 s).flip e3_03.flip)
    (by decide) (by decide)

theorem c4_23 : s.Cross 58 4 2 3 := Quick.joint
    (Quick.via_two (by decide) e14_23 e14_13
      (Quick.first s 2 2 0) e14_02.flip
      (c4_01 s) e14_01)
    (Quick.via_two (by decide) e14_23.flip e14_02
      (Quick.first s 2 3 1) e14_13.flip
      (c4_01 s).flip e14_01.flip)
    (by decide) (by decide)

theorem c8_23 : s.Cross 58 8 2 3 := Quick.joint
    (Quick.via_two (by decide) e42_23 e42_03
      (c18_12 s).flip e42_12.flip
      (Quick.first s 0 1 0) e42_01.flip)
    (Quick.via_two (by decide) e42_23.flip e42_12
      (c18_03 s).flip e42_03.flip
      (Quick.first s 0 0 1) e42_01)
    (by decide) (by decide)

theorem c16_03 : s.Cross 68 16 0 3 := Quick.joint
    (Quick.via_one (by decide) e23_03 e23_23
      (c28_02 s) e23_02)
    (Quick.via_one (by decide) e23_03.flip e23_02.flip
      (Quick.first s 0 3 2) e23_23.flip)
    (by decide) (by decide)

theorem c11_12 : s.Cross 61 11 1 2 := Quick.joint
    (Quick.via_one (by decide) e36_12 e36_02
      (c7_01 s).flip e36_01.flip)
    (Quick.via_one (by decide) e36_12.flip e36_01
      (c23_02 s).flip e36_02.flip)
    (by decide) (by decide)

theorem c28_13 : s.Cross 78 28 1 3 := Quick.joint
    (Quick.via_two (by decide) e8_13 e8_03
      (Quick.first s 1 1 2) e8_12
      (c28_02 s).flip e8_02.flip)
    (Quick.via_one (by decide) e23_13.flip e23_12.flip
      (Quick.first s 0 3 2) e23_23.flip)
    (by decide) (by decide)

theorem c16_12 : s.Cross 87 16 1 2 := Quick.joint
    (Quick.via_one (by decide) e23_12 e23_23.flip
      (c28_13 s) e23_13)
    (Quick.via_one (by decide) e23_12.flip e23_13.flip
      (Quick.first s 0 2 3) e23_23)
    (by decide) (by decide)

theorem c29_02 : s.Cross 95 29 0 2 := Quick.joint
    (Quick.via_two (by decide) e44_02 e44_23.flip
      (c6_01 s) e44_01
      (c27_13 s) e44_13)
    (Quick.via_two (by decide) e44_02.flip e44_01.flip
      (c10_23 s) e44_23
      (c27_13 s).flip e44_13.flip)
    (by decide) (by decide)

theorem c12_12 : s.Cross 95 12 1 2 := Quick.joint
    (Quick.via_two (by decide) e26_12 e26_02
      (c24_13 s) e26_13
      (c11_03 s).flip e26_03.flip)
    (Quick.via_two (by decide) e26_12.flip e26_13.flip
      (c24_02 s).flip e26_02.flip
      (c11_03 s) e26_03)
    (by decide) (by decide)

theorem c8_01 : s.Cross 106 8 0 1 := Quick.joint
    (Quick.via_two (by decide) e5_01 e5_12.flip
      (Quick.first s 1 0 3) e5_03
      (c8_23 s).flip e5_23.flip)
    (Quick.via_two (by decide) e5_01.flip e5_03.flip
      (Quick.first s 1 1 2) e5_12
      (c8_23 s) e5_23)
    (by decide) (by decide)

theorem c30_13 : s.Cross 121 30 1 3 := Quick.joint
    (Quick.via_two (by decide) e39_13 e39_23
      (c4_01 s).flip e39_01.flip
      (c23_02 s) e39_02)
    (Quick.via_two (by decide) e39_13.flip e39_01
      (c4_23 s).flip e39_23.flip
      (c23_02 s).flip e39_02.flip)
    (by decide) (by decide)

theorem c20_03 : s.Cross 143 20 0 3 := Quick.joint
    (Quick.via_two (by decide) e32_03 e32_23
      (c7_01 s) e32_01
      (c15_12 s) e32_12)
    (Quick.via_two (by decide) e32_03.flip e32_01.flip
      (c7_23 s).flip e32_23.flip
      (c15_12 s).flip e32_12.flip)
    (by decide) (by decide)

theorem c12_03 : s.Cross 159 12 0 3 := Quick.joint
    (Quick.via_two (by decide) e17_03 e17_13
      (Quick.first s 2 0 2) e17_02
      (c12_12 s).flip e17_12.flip)
    (Quick.via_two (by decide) e17_03.flip e17_02.flip
      (Quick.first s 2 3 1) e17_13.flip
      (c12_12 s) e17_12)
    (by decide) (by decide)

theorem c29_13 : s.Cross 159 29 1 3 := Quick.joint
    (Quick.via_two (by decide) e6_13 e6_03
      (Quick.first s 1 1 2) e6_12
      (c29_02 s).flip e6_02.flip)
    (Quick.via_two (by decide) e6_13.flip e6_12.flip
      (Quick.first s 1 3 0) e6_03.flip
      (c29_02 s) e6_02)
    (by decide) (by decide)

theorem c15_03 : s.Cross 249 15 0 3 := Quick.joint
    (Quick.via_two (by decide) e50_03 e50_13
      (c29_02 s) e50_02
      (c12_12 s).flip e50_12.flip)
    (Quick.via_two (by decide) e28_03.flip e28_01.flip
      (c8_23 s).flip e28_23.flip
      (c16_12 s).flip e28_12.flip)
    (by decide) (by decide)

theorem c30_02 : s.Cross 232 30 0 2 := Quick.joint
    (Quick.via_two (by decide) e48_02 e48_12
      (c13_03 s) e48_03
      (c30_13 s).flip e48_13.flip)
    (Quick.via_two (by decide) e49_02.flip e49_03.flip
      (Quick.first s 1 2 1) e49_12.flip
      (c30_13 s) e49_13)
    (by decide) (by decide)

theorem c22_02 : s.Cross 228 22 0 2 := Quick.joint
    (Quick.via_two (by decide) e51_02 e51_12
      (c12_03 s) e51_03
      (c25_13 s).flip e51_13.flip)
    (Quick.via_two (by decide) e51_02.flip e51_03.flip
      (c12_12 s).flip e51_12.flip
      (c25_13 s) e51_13)
    (by decide) (by decide)

theorem c20_12 : s.Cross 226 20 1 2 := Quick.joint
    (Quick.via_two (by decide) e21_12 e21_02
      (Quick.first s 2 1 3) e21_13
      (c20_03 s).flip e21_03.flip)
    (Quick.via_two (by decide) e21_12.flip e21_13.flip
      (Quick.first s 2 2 0) e21_02.flip
      (c20_03 s) e21_03)
    (by decide) (by decide)

theorem c22_13 : s.Cross 347 22 1 3 := Quick.joint
    (Quick.via_two (by decide) e18_13 e18_03
      (Quick.first s 1 1 2) e18_12
      (c22_02 s).flip e18_02.flip)
    (Quick.via_two (by decide) e18_13.flip e18_12.flip
      (Quick.first s 1 3 0) e18_03.flip
      (c22_02 s) e18_02)
    (by decide) (by decide)

end
end MIPStar.Connes.Phase3Wing.RushWing
