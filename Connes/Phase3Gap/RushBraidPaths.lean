import Connes.Braid.FrameEdges
import Connes.Phase3Gap.QuickLink

/-! Same Braid.Frame table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.RushBraid
open Square Win Braid.Frame
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem c5_01 : s.Cross 24 5 0 1 := Quick.joint
    (Quick.via_one (by decide) e15_01 e15_12.flip
      (Quick.first s 2 0 2) e15_02)
    (Quick.via_one (by decide) e15_01.flip e15_03.flip
      (Quick.first s 2 1 3) e15_13)
    (by decide) (by decide)

theorem c8_01 : s.Cross 24 8 0 1 := Quick.joint
    (Quick.via_one (by decide) e3_01 e3_13.flip
      (Quick.first s 1 0 3) e3_03)
    (Quick.via_one (by decide) e3_01.flip e3_02.flip
      (Quick.first s 1 1 2) e3_12)
    (by decide) (by decide)

theorem c10_01 : s.Cross 24 10 0 1 := Quick.joint
    (Quick.via_one (by decide) e7_01 e7_12.flip
      (Quick.first s 2 0 2) e7_02)
    (Quick.via_one (by decide) e7_01.flip e7_03.flip
      (Quick.first s 2 1 3) e7_13)
    (by decide) (by decide)

theorem c21_02 : s.Cross 24 21 0 2 := Quick.joint
    (Quick.via_one (by decide) e20_02 e20_12
      (Quick.first s 0 0 1) e20_01)
    (Quick.via_one (by decide) e20_02.flip e20_03.flip
      (Quick.first s 0 2 3) e20_23)
    (by decide) (by decide)

theorem c23_02 : s.Cross 24 23 0 2 := Quick.joint
    (Quick.via_one (by decide) e16_02 e16_23.flip
      (Quick.first s 1 0 3) e16_03)
    (Quick.via_one (by decide) e16_02.flip e16_01.flip
      (Quick.first s 1 2 1) e16_12.flip)
    (by decide) (by decide)

theorem c25_02 : s.Cross 24 25 0 2 := Quick.joint
    (Quick.via_one (by decide) e10_02 e10_23.flip
      (Quick.first s 1 0 3) e10_03)
    (Quick.via_one (by decide) e10_02.flip e10_01.flip
      (Quick.first s 1 2 1) e10_12.flip)
    (by decide) (by decide)

theorem c26_02 : s.Cross 24 26 0 2 := Quick.joint
    (Quick.via_one (by decide) e9_02 e9_12
      (Quick.first s 0 0 1) e9_01)
    (Quick.via_one (by decide) e9_02.flip e9_03.flip
      (Quick.first s 0 2 3) e9_23)
    (by decide) (by decide)

theorem c13_03 : s.Cross 24 13 0 3 := Quick.joint
    (Quick.via_one (by decide) e20_03 e20_13
      (Quick.first s 0 0 1) e20_01)
    (Quick.via_one (by decide) e20_03.flip e20_02.flip
      (Quick.first s 0 3 2) e20_23.flip)
    (by decide) (by decide)

theorem c19_03 : s.Cross 24 19 0 3 := Quick.joint
    (Quick.via_one (by decide) e15_03 e15_23
      (Quick.first s 2 0 2) e15_02)
    (Quick.via_one (by decide) e15_03.flip e15_01.flip
      (Quick.first s 2 3 1) e15_13.flip)
    (by decide) (by decide)

theorem c15_03 : s.Cross 24 15 0 3 := Quick.joint
    (Quick.via_one (by decide) e9_03 e9_13
      (Quick.first s 0 0 1) e9_01)
    (Quick.via_one (by decide) e9_03.flip e9_02.flip
      (Quick.first s 0 3 2) e9_23.flip)
    (by decide) (by decide)

theorem c16_03 : s.Cross 24 16 0 3 := Quick.joint
    (Quick.via_one (by decide) e7_03 e7_23
      (Quick.first s 2 0 2) e7_02)
    (Quick.via_one (by decide) e7_03.flip e7_01.flip
      (Quick.first s 2 3 1) e7_13.flip)
    (by decide) (by decide)

theorem c13_12 : s.Cross 24 13 1 2 := Quick.joint
    (Quick.via_one (by decide) e20_12 e20_02
      (Quick.first s 0 1 0) e20_01.flip)
    (Quick.via_one (by decide) e20_12.flip e20_13.flip
      (Quick.first s 0 2 3) e20_23)
    (by decide) (by decide)

theorem c15_12 : s.Cross 24 15 1 2 := Quick.joint
    (Quick.via_one (by decide) e9_12 e9_02
      (Quick.first s 0 1 0) e9_01.flip)
    (Quick.via_one (by decide) e9_12.flip e9_13.flip
      (Quick.first s 0 2 3) e9_23)
    (by decide) (by decide)

theorem c16_12 : s.Cross 24 16 1 2 := Quick.joint
    (Quick.via_one (by decide) e7_12 e7_23.flip
      (Quick.first s 2 1 3) e7_13)
    (Quick.via_one (by decide) e7_12.flip e7_01
      (Quick.first s 2 2 0) e7_02.flip)
    (by decide) (by decide)

theorem c17_12 : s.Cross 24 17 1 2 := Quick.joint
    (Quick.via_one (by decide) e5_12 e5_23.flip
      (Quick.first s 2 1 3) e5_13)
    (Quick.via_one (by decide) e5_12.flip e5_01
      (Quick.first s 2 2 0) e5_02.flip)
    (by decide) (by decide)

theorem c19_12 : s.Cross 24 19 1 2 := Quick.joint
    (Quick.via_one (by decide) e15_12 e15_23.flip
      (Quick.first s 2 1 3) e15_13)
    (Quick.via_one (by decide) e15_12.flip e15_01
      (Quick.first s 2 2 0) e15_02.flip)
    (by decide) (by decide)

theorem c21_13 : s.Cross 24 21 1 3 := Quick.joint
    (Quick.via_one (by decide) e20_13 e20_03
      (Quick.first s 0 1 0) e20_01.flip)
    (Quick.via_one (by decide) e20_13.flip e20_12.flip
      (Quick.first s 0 3 2) e20_23.flip)
    (by decide) (by decide)

theorem c30_13 : s.Cross 24 30 1 3 := Quick.joint
    (Quick.via_one (by decide) e11_13 e11_23
      (Quick.first s 1 1 2) e11_12)
    (Quick.via_one (by decide) e11_13.flip e11_01
      (Quick.first s 1 3 0) e11_03.flip)
    (by decide) (by decide)

theorem c26_13 : s.Cross 24 26 1 3 := Quick.joint
    (Quick.via_one (by decide) e9_13 e9_03
      (Quick.first s 0 1 0) e9_01.flip)
    (Quick.via_one (by decide) e9_13.flip e9_12.flip
      (Quick.first s 0 3 2) e9_23.flip)
    (by decide) (by decide)

theorem c12_23 : s.Cross 24 12 2 3 := Quick.joint
    (Quick.via_one (by decide) e18_23 e18_03
      (Quick.first s 2 2 0) e18_02.flip)
    (Quick.via_one (by decide) e18_23.flip e18_12
      (Quick.first s 2 3 1) e18_13.flip)
    (by decide) (by decide)

theorem c5_23 : s.Cross 24 5 2 3 := Quick.joint
    (Quick.via_one (by decide) e15_23 e15_03
      (Quick.first s 2 2 0) e15_02.flip)
    (Quick.via_one (by decide) e15_23.flip e15_12
      (Quick.first s 2 3 1) e15_13.flip)
    (by decide) (by decide)

theorem c10_23 : s.Cross 24 10 2 3 := Quick.joint
    (Quick.via_one (by decide) e7_23 e7_03
      (Quick.first s 2 2 0) e7_02.flip)
    (Quick.via_one (by decide) e7_23.flip e7_12
      (Quick.first s 2 3 1) e7_13.flip)
    (by decide) (by decide)

theorem c4_01 : s.Cross 36 4 0 1 := Quick.joint
    (Quick.via_one (by decide) e16_01 e16_12.flip
      (c23_02 s) e16_02)
    (Quick.via_one (by decide) e16_01.flip e16_02.flip
      (Quick.first s 1 1 2) e16_12)
    (by decide) (by decide)

theorem c7_01 : s.Cross 36 7 0 1 := Quick.joint
    (Quick.via_one (by decide) e10_01 e10_12.flip
      (c25_02 s) e10_02)
    (Quick.via_one (by decide) e10_01.flip e10_02.flip
      (Quick.first s 1 1 2) e10_12)
    (by decide) (by decide)

theorem c9_01 : s.Cross 36 9 0 1 := Quick.joint
    (Quick.via_one (by decide) e5_01 e5_12.flip
      (Quick.first s 2 0 2) e5_02)
    (Quick.via_one (by decide) e5_01.flip e5_02.flip
      (c17_12 s) e5_12)
    (by decide) (by decide)

theorem c11_01 : s.Cross 36 11 0 1 := Quick.joint
    (Quick.via_one (by decide) e11_01 e11_13.flip
      (Quick.first s 1 0 3) e11_03)
    (Quick.via_one (by decide) e11_01.flip e11_03.flip
      (c30_13 s) e11_13)
    (by decide) (by decide)

theorem c28_02 : s.Cross 36 28 0 2 := Quick.joint
    (Quick.via_one (by decide) e3_02 e3_12
      (c8_01 s) e3_01)
    (Quick.via_one (by decide) e3_02.flip e3_01.flip
      (Quick.first s 1 2 1) e3_12.flip)
    (by decide) (by decide)

theorem c20_03 : s.Cross 36 20 0 3 := Quick.joint
    (Quick.via_one (by decide) e18_03 e18_23
      (Quick.first s 2 0 2) e18_02)
    (Quick.via_one (by decide) e18_03.flip e18_02.flip
      (c12_23 s).flip e18_23.flip)
    (by decide) (by decide)

theorem c20_12 : s.Cross 36 20 1 2 := Quick.joint
    (Quick.via_one (by decide) e18_12 e18_23.flip
      (Quick.first s 2 1 3) e18_13)
    (Quick.via_one (by decide) e18_12.flip e18_13.flip
      (c12_23 s) e18_23)
    (by decide) (by decide)

theorem c28_13 : s.Cross 36 28 1 3 := Quick.joint
    (Quick.via_one (by decide) e3_13 e3_03
      (c8_01 s).flip e3_01.flip)
    (Quick.via_one (by decide) e3_13.flip e3_01
      (Quick.first s 1 3 0) e3_03.flip)
    (by decide) (by decide)

theorem c11_23 : s.Cross 36 11 2 3 := Quick.joint
    (Quick.via_one (by decide) e11_23 e11_13
      (Quick.first s 1 2 1) e11_12.flip)
    (Quick.via_one (by decide) e11_23.flip e11_12
      (c30_13 s).flip e11_13.flip)
    (by decide) (by decide)

theorem c9_23 : s.Cross 36 9 2 3 := Quick.joint
    (Quick.via_one (by decide) e5_23 e5_13
      (c17_12 s).flip e5_12.flip)
    (Quick.via_one (by decide) e5_23.flip e5_12
      (Quick.first s 2 3 1) e5_13.flip)
    (by decide) (by decide)

theorem c7_23 : s.Cross 36 7 2 3 := Quick.joint
    (Quick.via_one (by decide) e10_23 e10_03
      (c25_02 s).flip e10_02.flip)
    (Quick.via_one (by decide) e10_23.flip e10_02
      (Quick.first s 1 3 0) e10_03.flip)
    (by decide) (by decide)

theorem c4_23 : s.Cross 36 4 2 3 := Quick.joint
    (Quick.via_one (by decide) e16_23 e16_03
      (c23_02 s).flip e16_02.flip)
    (Quick.via_one (by decide) e16_23.flip e16_02
      (Quick.first s 1 3 0) e16_03.flip)
    (by decide) (by decide)

theorem c24_02 : s.Cross 47 24 0 2 := Quick.joint
    (Quick.via_one (by decide) e40_02 e40_12
      (Quick.first s 0 0 1) e40_01)
    (Quick.via_one (by decide) e40_02.flip e40_03.flip
      (c9_23 s) e40_23)
    (by decide) (by decide)

theorem c14_03 : s.Cross 47 14 0 3 := Quick.joint
    (Quick.via_one (by decide) e40_03 e40_13
      (Quick.first s 0 0 1) e40_01)
    (Quick.via_one (by decide) e40_03.flip e40_02.flip
      (c9_23 s).flip e40_23.flip)
    (by decide) (by decide)

theorem c14_12 : s.Cross 47 14 1 2 := Quick.joint
    (Quick.via_one (by decide) e40_12 e40_02
      (Quick.first s 0 1 0) e40_01.flip)
    (Quick.via_one (by decide) e40_12.flip e40_13.flip
      (c9_23 s) e40_23)
    (by decide) (by decide)

theorem c24_13 : s.Cross 47 24 1 3 := Quick.joint
    (Quick.via_one (by decide) e40_13 e40_03
      (Quick.first s 0 1 0) e40_01.flip)
    (Quick.via_one (by decide) e40_13.flip e40_12.flip
      (c9_23 s).flip e40_23.flip)
    (by decide) (by decide)

theorem c25_13 : s.Cross 44 25 1 3 := Quick.joint
    (Quick.via_one (by decide) e34_13 e34_23
      (c15_12 s) e34_12)
    (Quick.via_one (by decide) e34_13.flip e34_01
      (c15_03 s).flip e34_03.flip)
    (by decide) (by decide)

theorem c17_03 : s.Cross 58 17 0 3 := Quick.joint
    (Quick.via_two (by decide) e6_03 e6_23
      (Quick.first s 0 0 1) e6_01
      (c17_12 s) e6_12)
    (Quick.via_two (by decide) e6_03.flip e6_01.flip
      (Quick.first s 0 3 2) e6_23.flip
      (c17_12 s).flip e6_12.flip)
    (by decide) (by decide)

theorem c23_13 : s.Cross 58 23 1 3 := Quick.joint
    (Quick.via_two (by decide) e19_13 e19_03
      (Quick.first s 1 1 2) e19_12
      (c21_02 s).flip e19_02.flip)
    (Quick.via_two (by decide) e19_13.flip e19_12.flip
      (Quick.first s 1 3 0) e19_03.flip
      (c21_02 s) e19_02)
    (by decide) (by decide)

theorem c8_23 : s.Cross 58 8 2 3 := Quick.joint
    (Quick.via_two (by decide) e4_23 e4_13
      (Quick.first s 2 2 0) e4_02.flip
      (c8_01 s) e4_01)
    (Quick.via_two (by decide) e4_23.flip e4_02
      (Quick.first s 2 3 1) e4_13.flip
      (c8_01 s).flip e4_01.flip)
    (by decide) (by decide)

theorem c30_02 : s.Cross 61 30 0 2 := Quick.joint
    (Quick.via_one (by decide) e43_02 e43_12
      (c11_01 s) e43_01)
    (Quick.via_one (by decide) e43_02.flip e43_03.flip
      (c11_23 s) e43_23)
    (by decide) (by decide)

theorem c22_13 : s.Cross 78 22 1 3 := Quick.joint
    (Quick.via_two (by decide) e48_13 e48_23
      (c10_01 s).flip e48_01.flip
      (c25_02 s) e48_02)
    (Quick.via_two (by decide) e48_13.flip e48_01
      (c10_23 s).flip e48_23.flip
      (c25_02 s).flip e48_02.flip)
    (by decide) (by decide)

theorem c29_13 : s.Cross 78 29 1 3 := Quick.joint
    (Quick.via_two (by decide) e37_13 e37_23
      (c5_01 s).flip e37_01.flip
      (c23_02 s) e37_02)
    (Quick.via_two (by decide) e37_13.flip e37_01
      (c5_23 s).flip e37_23.flip
      (c23_02 s).flip e37_02.flip)
    (by decide) (by decide)

theorem c27_13 : s.Cross 78 27 1 3 := Quick.joint
    (Quick.via_two (by decide) e23_13 e23_23
      (c5_01 s).flip e23_01.flip
      (c26_02 s) e23_02)
    (Quick.via_two (by decide) e23_13.flip e23_01
      (c5_23 s).flip e23_23.flip
      (c26_02 s).flip e23_02.flip)
    (by decide) (by decide)

theorem c18_12 : s.Cross 89 18 1 2 := Quick.joint
    (Quick.via_one (by decide) e43_12 e43_02
      (c11_01 s).flip e43_01.flip)
    (Quick.via_two (by decide) e42_12.flip e42_13.flip
      (c24_02 s).flip e42_02.flip
      (c16_03 s) e42_03)
    (by decide) (by decide)

theorem c18_03 : s.Cross 81 18 0 3 := Quick.joint
    (Quick.via_one (by decide) e43_03 e43_23
      (c30_02 s) e43_02)
    (Quick.via_one (by decide) e43_03.flip e43_02.flip
      (c11_23 s).flip e43_23.flip)
    (by decide) (by decide)

theorem c27_02 : s.Cross 95 27 0 2 := Quick.joint
    (Quick.via_two (by decide) e22_02 e22_12
      (c19_03 s) e22_03
      (c28_13 s).flip e22_13.flip)
    (Quick.via_two (by decide) e22_02.flip e22_03.flip
      (c19_12 s).flip e22_12.flip
      (c28_13 s) e22_13)
    (by decide) (by decide)

theorem c3_01 : s.Cross 143 3 0 1 := Quick.joint
    (Quick.via_two (by decide) e30_01 e30_13.flip
      (c28_02 s) e30_02
      (c8_23 s) e30_23)
    (Quick.via_two (by decide) e30_01.flip e30_02.flip
      (c28_13 s) e30_13
      (c8_23 s).flip e30_23.flip)
    (by decide) (by decide)

theorem c22_02 : s.Cross 135 22 0 2 := Quick.joint
    (Quick.via_two (by decide) e17_02 e17_23.flip
      (Quick.first s 0 0 1) e17_01
      (c22_13 s) e17_13)
    (Quick.via_two (by decide) e17_02.flip e17_01.flip
      (Quick.first s 0 2 3) e17_23
      (c22_13 s).flip e17_13.flip)
    (by decide) (by decide)

theorem c29_02 : s.Cross 154 29 0 2 := Quick.joint
    (Quick.via_two (by decide) e47_02 e47_23.flip
      (Quick.first s 0 0 1) e47_01
      (c29_13 s) e47_13)
    (Quick.via_two (by decide) e46_02.flip e46_01.flip
      (c7_23 s) e46_23
      (c29_13 s).flip e46_13.flip)
    (by decide) (by decide)

theorem c6_01 : s.Cross 199 6 0 1 := Quick.joint
    (Quick.via_two (by decide) e49_01 e49_13.flip
      (c22_02 s) e49_02
      (c12_23 s) e49_23)
    (Quick.via_two (by decide) e49_01.flip e49_02.flip
      (c22_13 s) e49_13
      (c12_23 s).flip e49_23.flip)
    (by decide) (by decide)

theorem c3_23 : s.Cross 226 3 2 3 := Quick.joint
    (Quick.via_two (by decide) e21_23 e21_13
      (Quick.first s 2 2 0) e21_02.flip
      (c3_01 s) e21_01)
    (Quick.via_two (by decide) e21_23.flip e21_02
      (Quick.first s 2 3 1) e21_13.flip
      (c3_01 s).flip e21_01.flip)
    (by decide) (by decide)

theorem c6_23 : s.Cross 306 6 2 3 := Quick.joint
    (Quick.via_two (by decide) e14_23 e14_13
      (Quick.first s 2 2 0) e14_02.flip
      (c6_01 s) e14_01)
    (Quick.via_two (by decide) e14_23.flip e14_02
      (Quick.first s 2 3 1) e14_13.flip
      (c6_01 s).flip e14_01.flip)
    (by decide) (by decide)

end
end MIPStar.Connes.Phase3Gap.RushBraid
