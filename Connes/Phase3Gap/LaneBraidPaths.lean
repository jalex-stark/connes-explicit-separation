import Connes.Braid.FrameEdges
import Connes.Phase3Gap.Lane
import Connes.Phase3Gap.LaneStart

/-! Same Braid.Frame table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.LaneBraid
open Square Win Braid.Frame
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem d4_10 : Lane.Dir s 28 4 1 0 :=
  Lane.via (by decide) e16_01.flip e16_02.flip
    (Lane.known (Lane.first s 1 1 2) e16_12)

theorem d4_32 : Lane.Dir s 28 4 3 2 :=
  Lane.via (by decide) e16_23.flip e16_02
    (Lane.known (Lane.first s 1 3 0) e16_03.flip)

theorem d5_01 : Lane.Dir s 28 5 0 1 :=
  Lane.via (by decide) e15_01 e15_12.flip
    (Lane.known (Lane.first s 2 0 2) e15_02)

theorem d5_10 : Lane.Dir s 28 5 1 0 :=
  Lane.via (by decide) e15_01.flip e15_03.flip
    (Lane.known (Lane.first s 2 1 3) e15_13)

theorem d5_23 : Lane.Dir s 28 5 2 3 :=
  Lane.via (by decide) e15_23 e15_03
    (Lane.known (Lane.first s 2 2 0) e15_02.flip)

theorem d5_32 : Lane.Dir s 28 5 3 2 :=
  Lane.via (by decide) e15_23.flip e15_12
    (Lane.known (Lane.first s 2 3 1) e15_13.flip)

theorem d7_10 : Lane.Dir s 28 7 1 0 :=
  Lane.via (by decide) e10_01.flip e10_02.flip
    (Lane.known (Lane.first s 1 1 2) e10_12)

theorem d7_32 : Lane.Dir s 28 7 3 2 :=
  Lane.via (by decide) e10_23.flip e10_02
    (Lane.known (Lane.first s 1 3 0) e10_03.flip)

theorem d8_01 : Lane.Dir s 28 8 0 1 :=
  Lane.via (by decide) e3_01 e3_13.flip
    (Lane.known (Lane.first s 1 0 3) e3_03)

theorem d8_10 : Lane.Dir s 28 8 1 0 :=
  Lane.via (by decide) e3_01.flip e3_02.flip
    (Lane.known (Lane.first s 1 1 2) e3_12)

theorem d9_01 : Lane.Dir s 28 9 0 1 :=
  Lane.via (by decide) e5_01 e5_12.flip
    (Lane.known (Lane.first s 2 0 2) e5_02)

theorem d9_32 : Lane.Dir s 28 9 3 2 :=
  Lane.via (by decide) e5_23.flip e5_12
    (Lane.known (Lane.first s 2 3 1) e5_13.flip)

theorem d10_01 : Lane.Dir s 28 10 0 1 :=
  Lane.via (by decide) e7_01 e7_12.flip
    (Lane.known (Lane.first s 2 0 2) e7_02)

theorem d10_10 : Lane.Dir s 28 10 1 0 :=
  Lane.via (by decide) e7_01.flip e7_03.flip
    (Lane.known (Lane.first s 2 1 3) e7_13)

theorem d10_23 : Lane.Dir s 28 10 2 3 :=
  Lane.via (by decide) e7_23 e7_03
    (Lane.known (Lane.first s 2 2 0) e7_02.flip)

theorem d10_32 : Lane.Dir s 28 10 3 2 :=
  Lane.via (by decide) e7_23.flip e7_12
    (Lane.known (Lane.first s 2 3 1) e7_13.flip)

theorem d11_01 : Lane.Dir s 28 11 0 1 :=
  Lane.via (by decide) e11_01 e11_13.flip
    (Lane.known (Lane.first s 1 0 3) e11_03)

theorem d11_23 : Lane.Dir s 28 11 2 3 :=
  Lane.via (by decide) e11_23 e11_13
    (Lane.known (Lane.first s 1 2 1) e11_12.flip)

theorem d12_23 : Lane.Dir s 28 12 2 3 :=
  Lane.via (by decide) e18_23 e18_03
    (Lane.known (Lane.first s 2 2 0) e18_02.flip)

theorem d12_32 : Lane.Dir s 28 12 3 2 :=
  Lane.via (by decide) e18_23.flip e18_12
    (Lane.known (Lane.first s 2 3 1) e18_13.flip)

theorem d13_03 : Lane.Dir s 28 13 0 3 :=
  Lane.via (by decide) e20_03 e20_13
    (Lane.known (Lane.first s 0 0 1) e20_01)

theorem d13_12 : Lane.Dir s 28 13 1 2 :=
  Lane.via (by decide) e20_12 e20_02
    (Lane.known (Lane.first s 0 1 0) e20_01.flip)

theorem d13_21 : Lane.Dir s 28 13 2 1 :=
  Lane.via (by decide) e20_12.flip e20_13.flip
    (Lane.known (Lane.first s 0 2 3) e20_23)

theorem d13_30 : Lane.Dir s 28 13 3 0 :=
  Lane.via (by decide) e20_03.flip e20_02.flip
    (Lane.known (Lane.first s 0 3 2) e20_23.flip)

theorem d14_03 : Lane.Dir s 28 14 0 3 :=
  Lane.via (by decide) e40_03 e40_13
    (Lane.known (Lane.first s 0 0 1) e40_01)

theorem d14_12 : Lane.Dir s 28 14 1 2 :=
  Lane.via (by decide) e40_12 e40_02
    (Lane.known (Lane.first s 0 1 0) e40_01.flip)

theorem d15_03 : Lane.Dir s 28 15 0 3 :=
  Lane.via (by decide) e9_03 e9_13
    (Lane.known (Lane.first s 0 0 1) e9_01)

theorem d15_12 : Lane.Dir s 28 15 1 2 :=
  Lane.via (by decide) e9_12 e9_02
    (Lane.known (Lane.first s 0 1 0) e9_01.flip)

theorem d15_21 : Lane.Dir s 28 15 2 1 :=
  Lane.via (by decide) e9_12.flip e9_13.flip
    (Lane.known (Lane.first s 0 2 3) e9_23)

theorem d15_30 : Lane.Dir s 28 15 3 0 :=
  Lane.via (by decide) e9_03.flip e9_02.flip
    (Lane.known (Lane.first s 0 3 2) e9_23.flip)

theorem d16_03 : Lane.Dir s 28 16 0 3 :=
  Lane.via (by decide) e7_03 e7_23
    (Lane.known (Lane.first s 2 0 2) e7_02)

theorem d16_12 : Lane.Dir s 28 16 1 2 :=
  Lane.via (by decide) e7_12 e7_23.flip
    (Lane.known (Lane.first s 2 1 3) e7_13)

theorem d16_21 : Lane.Dir s 28 16 2 1 :=
  Lane.via (by decide) e7_12.flip e7_01
    (Lane.known (Lane.first s 2 2 0) e7_02.flip)

theorem d16_30 : Lane.Dir s 28 16 3 0 :=
  Lane.via (by decide) e7_03.flip e7_01.flip
    (Lane.known (Lane.first s 2 3 1) e7_13.flip)

theorem d17_12 : Lane.Dir s 28 17 1 2 :=
  Lane.via (by decide) e5_12 e5_23.flip
    (Lane.known (Lane.first s 2 1 3) e5_13)

theorem d17_21 : Lane.Dir s 28 17 2 1 :=
  Lane.via (by decide) e5_12.flip e5_01
    (Lane.known (Lane.first s 2 2 0) e5_02.flip)

theorem d19_03 : Lane.Dir s 28 19 0 3 :=
  Lane.via (by decide) e15_03 e15_23
    (Lane.known (Lane.first s 2 0 2) e15_02)

theorem d19_12 : Lane.Dir s 28 19 1 2 :=
  Lane.via (by decide) e15_12 e15_23.flip
    (Lane.known (Lane.first s 2 1 3) e15_13)

theorem d19_21 : Lane.Dir s 28 19 2 1 :=
  Lane.via (by decide) e15_12.flip e15_01
    (Lane.known (Lane.first s 2 2 0) e15_02.flip)

theorem d19_30 : Lane.Dir s 28 19 3 0 :=
  Lane.via (by decide) e15_03.flip e15_01.flip
    (Lane.known (Lane.first s 2 3 1) e15_13.flip)

theorem d20_03 : Lane.Dir s 28 20 0 3 :=
  Lane.via (by decide) e18_03 e18_23
    (Lane.known (Lane.first s 2 0 2) e18_02)

theorem d20_12 : Lane.Dir s 28 20 1 2 :=
  Lane.via (by decide) e18_12 e18_23.flip
    (Lane.known (Lane.first s 2 1 3) e18_13)

theorem d21_02 : Lane.Dir s 28 21 0 2 :=
  Lane.via (by decide) e20_02 e20_12
    (Lane.known (Lane.first s 0 0 1) e20_01)

theorem d21_13 : Lane.Dir s 28 21 1 3 :=
  Lane.via (by decide) e20_13 e20_03
    (Lane.known (Lane.first s 0 1 0) e20_01.flip)

theorem d21_20 : Lane.Dir s 28 21 2 0 :=
  Lane.via (by decide) e20_02.flip e20_03.flip
    (Lane.known (Lane.first s 0 2 3) e20_23)

theorem d21_31 : Lane.Dir s 28 21 3 1 :=
  Lane.via (by decide) e20_13.flip e20_12.flip
    (Lane.known (Lane.first s 0 3 2) e20_23.flip)

theorem d23_02 : Lane.Dir s 28 23 0 2 :=
  Lane.via (by decide) e16_02 e16_23.flip
    (Lane.known (Lane.first s 1 0 3) e16_03)

theorem d23_20 : Lane.Dir s 28 23 2 0 :=
  Lane.via (by decide) e16_02.flip e16_01.flip
    (Lane.known (Lane.first s 1 2 1) e16_12.flip)

theorem d24_02 : Lane.Dir s 28 24 0 2 :=
  Lane.via (by decide) e40_02 e40_12
    (Lane.known (Lane.first s 0 0 1) e40_01)

theorem d24_13 : Lane.Dir s 28 24 1 3 :=
  Lane.via (by decide) e40_13 e40_03
    (Lane.known (Lane.first s 0 1 0) e40_01.flip)

theorem d25_02 : Lane.Dir s 28 25 0 2 :=
  Lane.via (by decide) e10_02 e10_23.flip
    (Lane.known (Lane.first s 1 0 3) e10_03)

theorem d25_20 : Lane.Dir s 28 25 2 0 :=
  Lane.via (by decide) e10_02.flip e10_01.flip
    (Lane.known (Lane.first s 1 2 1) e10_12.flip)

theorem d26_02 : Lane.Dir s 28 26 0 2 :=
  Lane.via (by decide) e9_02 e9_12
    (Lane.known (Lane.first s 0 0 1) e9_01)

theorem d26_13 : Lane.Dir s 28 26 1 3 :=
  Lane.via (by decide) e9_13 e9_03
    (Lane.known (Lane.first s 0 1 0) e9_01.flip)

theorem d26_20 : Lane.Dir s 28 26 2 0 :=
  Lane.via (by decide) e9_02.flip e9_03.flip
    (Lane.known (Lane.first s 0 2 3) e9_23)

theorem d26_31 : Lane.Dir s 28 26 3 1 :=
  Lane.via (by decide) e9_13.flip e9_12.flip
    (Lane.known (Lane.first s 0 3 2) e9_23.flip)

theorem d28_20 : Lane.Dir s 28 28 2 0 :=
  Lane.via (by decide) e3_02.flip e3_01.flip
    (Lane.known (Lane.first s 1 2 1) e3_12.flip)

theorem d28_31 : Lane.Dir s 28 28 3 1 :=
  Lane.via (by decide) e3_13.flip e3_01
    (Lane.known (Lane.first s 1 3 0) e3_03.flip)

theorem d30_13 : Lane.Dir s 28 30 1 3 :=
  Lane.via (by decide) e11_13 e11_23
    (Lane.known (Lane.first s 1 1 2) e11_12)

theorem d30_31 : Lane.Dir s 28 30 3 1 :=
  Lane.via (by decide) e11_13.flip e11_01
    (Lane.known (Lane.first s 1 3 0) e11_03.flip)

theorem d4_01 : Lane.Dir s 43 4 0 1 :=
  Lane.via (by decide) e34_01 e34_13.flip
    (Lane.go (d15_03 s) e34_03)

theorem d4_23 : Lane.Dir s 43 4 2 3 :=
  Lane.via (by decide) e16_23 e16_03
    (Lane.go (d23_20 s) e16_02.flip)

theorem d7_01 : Lane.Dir s 43 7 0 1 :=
  Lane.via (by decide) e10_01 e10_12.flip
    (Lane.go (d25_02 s) e10_02)

theorem d7_23 : Lane.Dir s 43 7 2 3 :=
  Lane.via (by decide) e10_23 e10_03
    (Lane.go (d25_20 s) e10_02.flip)

theorem d9_10 : Lane.Dir s 43 9 1 0 :=
  Lane.via (by decide) e5_01.flip e5_02.flip
    (Lane.go (d17_12 s) e5_12)

theorem d9_23 : Lane.Dir s 43 9 2 3 :=
  Lane.via (by decide) e5_23 e5_13
    (Lane.go (d17_21 s) e5_12.flip)

theorem d11_10 : Lane.Dir s 43 11 1 0 :=
  Lane.via (by decide) e11_01.flip e11_03.flip
    (Lane.go (d30_13 s) e11_13)

theorem d11_32 : Lane.Dir s 43 11 3 2 :=
  Lane.via (by decide) e11_23.flip e11_12
    (Lane.go (d30_31 s) e11_13.flip)

theorem d14_30 : Lane.Dir s 43 14 3 0 :=
  Lane.via (by decide) e40_03.flip e40_02.flip
    (Lane.go (d9_32 s) e40_23.flip)

theorem d20_21 : Lane.Dir s 43 20 2 1 :=
  Lane.via (by decide) e18_12.flip e18_13.flip
    (Lane.go (d12_23 s) e18_23)

theorem d20_30 : Lane.Dir s 43 20 3 0 :=
  Lane.via (by decide) e18_03.flip e18_02.flip
    (Lane.go (d12_32 s) e18_23.flip)

theorem d24_31 : Lane.Dir s 43 24 3 1 :=
  Lane.via (by decide) e40_13.flip e40_12.flip
    (Lane.go (d9_32 s) e40_23.flip)

theorem d25_13 : Lane.Dir s 43 25 1 3 :=
  Lane.via (by decide) e34_13 e34_03
    (Lane.go (d4_10 s) e34_01.flip)

theorem d25_31 : Lane.Dir s 43 25 3 1 :=
  Lane.via (by decide) e34_13.flip e34_01
    (Lane.go (d15_30 s) e34_03.flip)

theorem d28_02 : Lane.Dir s 43 28 0 2 :=
  Lane.via (by decide) e3_02 e3_12
    (Lane.go (d8_01 s) e3_01)

theorem d28_13 : Lane.Dir s 43 28 1 3 :=
  Lane.via (by decide) e3_13 e3_03
    (Lane.go (d8_10 s) e3_01.flip)

theorem d30_02 : Lane.Dir s 43 30 0 2 :=
  Lane.via (by decide) e43_02 e43_12
    (Lane.go (d11_01 s) e43_01)

theorem d30_20 : Lane.Dir s 43 30 2 0 :=
  Lane.via (by decide) e43_02.flip e43_03.flip
    (Lane.go (d11_23 s) e43_23)

theorem d14_21 : Lane.Dir s 58 14 2 1 :=
  Lane.via (by decide) e40_12.flip e40_13.flip
    (Lane.go (d9_23 s) e40_23)

theorem d18_03 : Lane.Dir s 58 18 0 3 :=
  Lane.via (by decide) e43_03 e43_23
    (Lane.go (d30_02 s) e43_02)

theorem d18_12 : Lane.Dir s 58 18 1 2 :=
  Lane.via (by decide) e43_12 e43_02
    (Lane.go (d11_10 s) e43_01.flip)

theorem d18_21 : Lane.Dir s 58 18 2 1 :=
  Lane.via (by decide) e43_12.flip e43_01
    (Lane.go (d30_20 s) e43_02.flip)

theorem d18_30 : Lane.Dir s 58 18 3 0 :=
  Lane.via (by decide) e43_03.flip e43_02.flip
    (Lane.go (d11_32 s) e43_23.flip)

theorem d24_20 : Lane.Dir s 58 24 2 0 :=
  Lane.via (by decide) e40_02.flip e40_03.flip
    (Lane.go (d9_23 s) e40_23)

theorem d8_23 : Lane.Dir s 61 8 2 3 :=
  Lane.via (by decide) e4_23 e4_13
    (Lane.link
      (Lane.known (Lane.first s 2 2 0) e4_02.flip)
      (Lane.go (d8_01 s) e4_01))

theorem d8_32 : Lane.Dir s 61 8 3 2 :=
  Lane.via (by decide) e4_23.flip e4_02
    (Lane.link
      (Lane.known (Lane.first s 2 3 1) e4_13.flip)
      (Lane.go (d8_10 s) e4_01.flip))

theorem d17_03 : Lane.Dir s 61 17 0 3 :=
  Lane.via (by decide) e6_03 e6_23
    (Lane.link
      (Lane.known (Lane.first s 0 0 1) e6_01)
      (Lane.go (d17_12 s) e6_12))

theorem d17_30 : Lane.Dir s 61 17 3 0 :=
  Lane.via (by decide) e6_03.flip e6_01.flip
    (Lane.link
      (Lane.known (Lane.first s 0 3 2) e6_23.flip)
      (Lane.go (d17_21 s) e6_12.flip))

theorem d23_13 : Lane.Dir s 61 23 1 3 :=
  Lane.via (by decide) e19_13 e19_03
    (Lane.link
      (Lane.known (Lane.first s 1 1 2) e19_12)
      (Lane.go (d21_20 s) e19_02.flip))

theorem d23_31 : Lane.Dir s 61 23 3 1 :=
  Lane.via (by decide) e19_13.flip e19_12.flip
    (Lane.link
      (Lane.known (Lane.first s 1 3 0) e19_03.flip)
      (Lane.go (d21_02 s) e19_02))

theorem d22_13 : Lane.Dir s 76 22 1 3 :=
  Lane.via (by decide) e48_13 e48_23
    (Lane.link
      (Lane.go (d10_10 s) e48_01.flip)
      (Lane.go (d25_02 s) e48_02))

theorem d22_31 : Lane.Dir s 76 22 3 1 :=
  Lane.via (by decide) e24_13.flip e24_01
    (Lane.link
      (Lane.go (d5_32 s) e24_23.flip)
      (Lane.go (d28_20 s) e24_02.flip))

theorem d27_02 : Lane.Dir s 76 27 0 2 :=
  Lane.via (by decide) e22_02 e22_12
    (Lane.link
      (Lane.go (d19_03 s) e22_03)
      (Lane.go (d28_31 s) e22_13.flip))

theorem d27_13 : Lane.Dir s 76 27 1 3 :=
  Lane.via (by decide) e23_13 e23_23
    (Lane.link
      (Lane.go (d5_10 s) e23_01.flip)
      (Lane.go (d26_02 s) e23_02))

theorem d27_31 : Lane.Dir s 76 27 3 1 :=
  Lane.via (by decide) e23_13.flip e23_01
    (Lane.link
      (Lane.go (d5_32 s) e23_23.flip)
      (Lane.go (d26_20 s) e23_02.flip))

theorem d29_13 : Lane.Dir s 76 29 1 3 :=
  Lane.via (by decide) e37_13 e37_23
    (Lane.link
      (Lane.go (d5_10 s) e37_01.flip)
      (Lane.go (d23_02 s) e37_02))

theorem d29_31 : Lane.Dir s 76 29 3 1 :=
  Lane.via (by decide) e37_13.flip e37_01
    (Lane.link
      (Lane.go (d5_32 s) e37_23.flip)
      (Lane.go (d23_20 s) e37_02.flip))

theorem d27_20 : Lane.Dir s 91 27 2 0 :=
  Lane.via (by decide) e22_02.flip e22_03.flip
    (Lane.link
      (Lane.go (d19_21 s) e22_12.flip)
      (Lane.go (d28_13 s) e22_13))

theorem d22_02 : Lane.Dir s 109 22 0 2 :=
  Lane.via (by decide) e17_02 e17_23.flip
    (Lane.link
      (Lane.known (Lane.first s 0 0 1) e17_01)
      (Lane.go (d22_13 s) e17_13))

theorem d22_20 : Lane.Dir s 109 22 2 0 :=
  Lane.via (by decide) e17_02.flip e17_01.flip
    (Lane.link
      (Lane.known (Lane.first s 0 2 3) e17_23)
      (Lane.go (d22_31 s) e17_13.flip))

theorem d29_02 : Lane.Dir s 109 29 0 2 :=
  Lane.via (by decide) e47_02 e47_23.flip
    (Lane.link
      (Lane.known (Lane.first s 0 0 1) e47_01)
      (Lane.go (d29_13 s) e47_13))

theorem d3_01 : Lane.Dir s 124 3 0 1 :=
  Lane.via (by decide) e30_01 e30_13.flip
    (Lane.link
      (Lane.go (d28_02 s) e30_02)
      (Lane.go (d8_23 s) e30_23))

theorem d3_10 : Lane.Dir s 124 3 1 0 :=
  Lane.via (by decide) e30_01.flip e30_02.flip
    (Lane.link
      (Lane.go (d28_13 s) e30_13)
      (Lane.go (d8_32 s) e30_23.flip))

theorem d6_10 : Lane.Dir s 124 6 1 0 :=
  Lane.via (by decide) e49_01.flip e49_02.flip
    (Lane.link
      (Lane.go (d22_13 s) e49_13)
      (Lane.go (d12_32 s) e49_23.flip))

theorem d29_20 : Lane.Dir s 139 29 2 0 :=
  Lane.via (by decide) e46_02.flip e46_01.flip
    (Lane.link
      (Lane.go (d7_23 s) e46_23)
      (Lane.go (d29_31 s) e46_13.flip))

theorem d3_23 : Lane.Dir s 157 3 2 3 :=
  Lane.via (by decide) e21_23 e21_13
    (Lane.link
      (Lane.known (Lane.first s 2 2 0) e21_02.flip)
      (Lane.go (d3_01 s) e21_01))

theorem d3_32 : Lane.Dir s 157 3 3 2 :=
  Lane.via (by decide) e21_23.flip e21_02
    (Lane.link
      (Lane.known (Lane.first s 2 3 1) e21_13.flip)
      (Lane.go (d3_10 s) e21_01.flip))

theorem d6_01 : Lane.Dir s 157 6 0 1 :=
  Lane.via (by decide) e49_01 e49_13.flip
    (Lane.link
      (Lane.go (d22_02 s) e49_02)
      (Lane.go (d12_23 s) e49_23))

theorem d6_32 : Lane.Dir s 157 6 3 2 :=
  Lane.via (by decide) e14_23.flip e14_02
    (Lane.link
      (Lane.known (Lane.first s 2 3 1) e14_13.flip)
      (Lane.go (d6_10 s) e14_01.flip))

theorem d6_23 : Lane.Dir s 187 6 2 3 :=
  Lane.via (by decide) e50_23 e50_03
    (Lane.link
      (Lane.go (d20_21 s) e50_12.flip)
      (Lane.go (d6_10 s) e50_01.flip))

theorem c5_01 : s.Cross 23 5 0 1 :=
  Lane.cross (d5_01 s) (d5_10 s) (by decide) (by decide)

theorem c8_01 : s.Cross 23 8 0 1 :=
  Lane.cross (d8_01 s) (d8_10 s) (by decide) (by decide)

theorem c10_01 : s.Cross 23 10 0 1 :=
  Lane.cross (d10_01 s) (d10_10 s) (by decide) (by decide)

theorem c21_02 : s.Cross 23 21 0 2 :=
  Lane.cross (d21_02 s) (d21_20 s) (by decide) (by decide)

theorem c23_02 : s.Cross 23 23 0 2 :=
  Lane.cross (d23_02 s) (d23_20 s) (by decide) (by decide)

theorem c25_02 : s.Cross 23 25 0 2 :=
  Lane.cross (d25_02 s) (d25_20 s) (by decide) (by decide)

theorem c26_02 : s.Cross 23 26 0 2 :=
  Lane.cross (d26_02 s) (d26_20 s) (by decide) (by decide)

theorem c13_03 : s.Cross 23 13 0 3 :=
  Lane.cross (d13_03 s) (d13_30 s) (by decide) (by decide)

theorem c19_03 : s.Cross 23 19 0 3 :=
  Lane.cross (d19_03 s) (d19_30 s) (by decide) (by decide)

theorem c15_03 : s.Cross 23 15 0 3 :=
  Lane.cross (d15_03 s) (d15_30 s) (by decide) (by decide)

theorem c16_03 : s.Cross 23 16 0 3 :=
  Lane.cross (d16_03 s) (d16_30 s) (by decide) (by decide)

theorem c13_12 : s.Cross 23 13 1 2 :=
  Lane.cross (d13_12 s) (d13_21 s) (by decide) (by decide)

theorem c15_12 : s.Cross 23 15 1 2 :=
  Lane.cross (d15_12 s) (d15_21 s) (by decide) (by decide)

theorem c16_12 : s.Cross 23 16 1 2 :=
  Lane.cross (d16_12 s) (d16_21 s) (by decide) (by decide)

theorem c17_12 : s.Cross 23 17 1 2 :=
  Lane.cross (d17_12 s) (d17_21 s) (by decide) (by decide)

theorem c19_12 : s.Cross 23 19 1 2 :=
  Lane.cross (d19_12 s) (d19_21 s) (by decide) (by decide)

theorem c21_13 : s.Cross 23 21 1 3 :=
  Lane.cross (d21_13 s) (d21_31 s) (by decide) (by decide)

theorem c30_13 : s.Cross 23 30 1 3 :=
  Lane.cross (d30_13 s) (d30_31 s) (by decide) (by decide)

theorem c26_13 : s.Cross 23 26 1 3 :=
  Lane.cross (d26_13 s) (d26_31 s) (by decide) (by decide)

theorem c12_23 : s.Cross 23 12 2 3 :=
  Lane.cross (d12_23 s) (d12_32 s) (by decide) (by decide)

theorem c5_23 : s.Cross 23 5 2 3 :=
  Lane.cross (d5_23 s) (d5_32 s) (by decide) (by decide)

theorem c10_23 : s.Cross 23 10 2 3 :=
  Lane.cross (d10_23 s) (d10_32 s) (by decide) (by decide)

theorem c4_01 : s.Cross 29 4 0 1 :=
  Lane.cross (d4_01 s) (d4_10 s) (by decide) (by decide)

theorem c7_01 : s.Cross 29 7 0 1 :=
  Lane.cross (d7_01 s) (d7_10 s) (by decide) (by decide)

theorem c9_01 : s.Cross 29 9 0 1 :=
  Lane.cross (d9_01 s) (d9_10 s) (by decide) (by decide)

theorem c11_01 : s.Cross 29 11 0 1 :=
  Lane.cross (d11_01 s) (d11_10 s) (by decide) (by decide)

theorem c28_02 : s.Cross 29 28 0 2 :=
  Lane.cross (d28_02 s) (d28_20 s) (by decide) (by decide)

theorem c20_03 : s.Cross 29 20 0 3 :=
  Lane.cross (d20_03 s) (d20_30 s) (by decide) (by decide)

theorem c20_12 : s.Cross 29 20 1 2 :=
  Lane.cross (d20_12 s) (d20_21 s) (by decide) (by decide)

theorem c28_13 : s.Cross 29 28 1 3 :=
  Lane.cross (d28_13 s) (d28_31 s) (by decide) (by decide)

theorem c11_23 : s.Cross 29 11 2 3 :=
  Lane.cross (d11_23 s) (d11_32 s) (by decide) (by decide)

theorem c9_23 : s.Cross 29 9 2 3 :=
  Lane.cross (d9_23 s) (d9_32 s) (by decide) (by decide)

theorem c7_23 : s.Cross 29 7 2 3 :=
  Lane.cross (d7_23 s) (d7_32 s) (by decide) (by decide)

theorem c4_23 : s.Cross 29 4 2 3 :=
  Lane.cross (d4_23 s) (d4_32 s) (by decide) (by decide)

theorem c24_02 : s.Cross 35 24 0 2 :=
  Lane.cross (d24_02 s) (d24_20 s) (by decide) (by decide)

theorem c14_03 : s.Cross 29 14 0 3 :=
  Lane.cross (d14_03 s) (d14_30 s) (by decide) (by decide)

theorem c14_12 : s.Cross 35 14 1 2 :=
  Lane.cross (d14_12 s) (d14_21 s) (by decide) (by decide)

theorem c24_13 : s.Cross 29 24 1 3 :=
  Lane.cross (d24_13 s) (d24_31 s) (by decide) (by decide)

theorem c25_13 : s.Cross 33 25 1 3 :=
  Lane.cross (d25_13 s) (d25_31 s) (by decide) (by decide)

theorem c17_03 : s.Cross 46 17 0 3 :=
  Lane.cross (d17_03 s) (d17_30 s) (by decide) (by decide)

theorem c23_13 : s.Cross 46 23 1 3 :=
  Lane.cross (d23_13 s) (d23_31 s) (by decide) (by decide)

theorem c8_23 : s.Cross 46 8 2 3 :=
  Lane.cross (d8_23 s) (d8_32 s) (by decide) (by decide)

theorem c30_02 : s.Cross 33 30 0 2 :=
  Lane.cross (d30_02 s) (d30_20 s) (by decide) (by decide)

theorem c22_13 : s.Cross 57 22 1 3 :=
  Lane.cross (d22_13 s) (d22_31 s) (by decide) (by decide)

theorem c29_13 : s.Cross 57 29 1 3 :=
  Lane.cross (d29_13 s) (d29_31 s) (by decide) (by decide)

theorem c27_13 : s.Cross 57 27 1 3 :=
  Lane.cross (d27_13 s) (d27_31 s) (by decide) (by decide)

theorem c18_12 : s.Cross 44 18 1 2 :=
  Lane.cross (d18_12 s) (d18_21 s) (by decide) (by decide)

theorem c18_03 : s.Cross 44 18 0 3 :=
  Lane.cross (d18_03 s) (d18_30 s) (by decide) (by decide)

theorem c27_02 : s.Cross 62 27 0 2 :=
  Lane.cross (d27_02 s) (d27_20 s) (by decide) (by decide)

theorem c3_01 : s.Cross 91 3 0 1 :=
  Lane.cross (d3_01 s) (d3_10 s) (by decide) (by decide)

theorem c22_02 : s.Cross 80 22 0 2 :=
  Lane.cross (d22_02 s) (d22_20 s) (by decide) (by decide)

theorem c29_02 : s.Cross 91 29 0 2 :=
  Lane.cross (d29_02 s) (d29_20 s) (by decide) (by decide)

theorem c6_01 : s.Cross 103 6 0 1 :=
  Lane.cross (d6_01 s) (d6_10 s) (by decide) (by decide)

theorem c3_23 : s.Cross 114 3 2 3 :=
  Lane.cross (d3_23 s) (d3_32 s) (by decide) (by decide)

theorem c6_23 : s.Cross 125 6 2 3 :=
  Lane.cross (d6_23 s) (d6_32 s) (by decide) (by decide)

end
end MIPStar.Connes.Phase3Gap.LaneBraid
