import Connes.SaberEdges
import Connes.Phase3Gap.Lane
import Connes.Phase3Gap.LaneStart

/-! Same Saber table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.LaneSaber
open Square Win Saber
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem d3_10 : Lane.Dir s 28 3 1 0 :=
  Lane.via (by decide) e17_01.flip e17_02.flip
    (Lane.known (Lane.first s 1 1 2) e17_12)

theorem d3_32 : Lane.Dir s 28 3 3 2 :=
  Lane.via (by decide) e17_23.flip e17_02
    (Lane.known (Lane.first s 1 3 0) e17_03.flip)

theorem d4_10 : Lane.Dir s 28 4 1 0 :=
  Lane.via (by decide) e21_01.flip e21_02.flip
    (Lane.known (Lane.first s 1 1 2) e21_12)

theorem d5_01 : Lane.Dir s 28 5 0 1 :=
  Lane.via (by decide) e9_01 e9_13.flip
    (Lane.known (Lane.first s 1 0 3) e9_03)

theorem d5_10 : Lane.Dir s 28 5 1 0 :=
  Lane.via (by decide) e9_01.flip e9_02.flip
    (Lane.known (Lane.first s 1 1 2) e9_12)

theorem d5_23 : Lane.Dir s 28 5 2 3 :=
  Lane.via (by decide) e9_23 e9_13
    (Lane.known (Lane.first s 1 2 1) e9_12.flip)

theorem d5_32 : Lane.Dir s 28 5 3 2 :=
  Lane.via (by decide) e9_23.flip e9_02
    (Lane.known (Lane.first s 1 3 0) e9_03.flip)

theorem d7_01 : Lane.Dir s 28 7 0 1 :=
  Lane.via (by decide) e8_01 e8_12.flip
    (Lane.known (Lane.first s 2 0 2) e8_02)

theorem d7_10 : Lane.Dir s 28 7 1 0 :=
  Lane.via (by decide) e8_01.flip e8_03.flip
    (Lane.known (Lane.first s 2 1 3) e8_13)

theorem d8_01 : Lane.Dir s 28 8 0 1 :=
  Lane.via (by decide) e12_01 e12_12.flip
    (Lane.known (Lane.first s 2 0 2) e12_02)

theorem d8_10 : Lane.Dir s 28 8 1 0 :=
  Lane.via (by decide) e12_01.flip e12_03.flip
    (Lane.known (Lane.first s 2 1 3) e12_13)

theorem d8_23 : Lane.Dir s 28 8 2 3 :=
  Lane.via (by decide) e12_23 e12_03
    (Lane.known (Lane.first s 2 2 0) e12_02.flip)

theorem d8_32 : Lane.Dir s 28 8 3 2 :=
  Lane.via (by decide) e12_23.flip e12_12
    (Lane.known (Lane.first s 2 3 1) e12_13.flip)

theorem d9_01 : Lane.Dir s 28 9 0 1 :=
  Lane.via (by decide) e13_01 e13_12.flip
    (Lane.known (Lane.first s 2 0 2) e13_02)

theorem d9_10 : Lane.Dir s 28 9 1 0 :=
  Lane.via (by decide) e13_01.flip e13_03.flip
    (Lane.known (Lane.first s 2 1 3) e13_13)

theorem d9_23 : Lane.Dir s 28 9 2 3 :=
  Lane.via (by decide) e13_23 e13_03
    (Lane.known (Lane.first s 2 2 0) e13_02.flip)

theorem d9_32 : Lane.Dir s 28 9 3 2 :=
  Lane.via (by decide) e13_23.flip e13_12
    (Lane.known (Lane.first s 2 3 1) e13_13.flip)

theorem d11_03 : Lane.Dir s 28 11 0 3 :=
  Lane.via (by decide) e13_03 e13_23
    (Lane.known (Lane.first s 2 0 2) e13_02)

theorem d11_12 : Lane.Dir s 28 11 1 2 :=
  Lane.via (by decide) e13_12 e13_23.flip
    (Lane.known (Lane.first s 2 1 3) e13_13)

theorem d11_21 : Lane.Dir s 28 11 2 1 :=
  Lane.via (by decide) e13_12.flip e13_01
    (Lane.known (Lane.first s 2 2 0) e13_02.flip)

theorem d11_30 : Lane.Dir s 28 11 3 0 :=
  Lane.via (by decide) e13_03.flip e13_01.flip
    (Lane.known (Lane.first s 2 3 1) e13_13.flip)

theorem d12_03 : Lane.Dir s 28 12 0 3 :=
  Lane.via (by decide) e12_03 e12_23
    (Lane.known (Lane.first s 2 0 2) e12_02)

theorem d12_12 : Lane.Dir s 28 12 1 2 :=
  Lane.via (by decide) e12_12 e12_23.flip
    (Lane.known (Lane.first s 2 1 3) e12_13)

theorem d12_21 : Lane.Dir s 28 12 2 1 :=
  Lane.via (by decide) e12_12.flip e12_01
    (Lane.known (Lane.first s 2 2 0) e12_02.flip)

theorem d12_30 : Lane.Dir s 28 12 3 0 :=
  Lane.via (by decide) e12_03.flip e12_01.flip
    (Lane.known (Lane.first s 2 3 1) e12_13.flip)

theorem d13_03 : Lane.Dir s 28 13 0 3 :=
  Lane.via (by decide) e20_03 e20_13
    (Lane.known (Lane.first s 0 0 1) e20_01)

theorem d13_12 : Lane.Dir s 28 13 1 2 :=
  Lane.via (by decide) e20_12 e20_02
    (Lane.known (Lane.first s 0 1 0) e20_01.flip)

theorem d13_21 : Lane.Dir s 28 13 2 1 :=
  Lane.via (by decide) e8_12.flip e8_01
    (Lane.known (Lane.first s 2 2 0) e8_02.flip)

theorem d13_30 : Lane.Dir s 28 13 3 0 :=
  Lane.via (by decide) e8_03.flip e8_01.flip
    (Lane.known (Lane.first s 2 3 1) e8_13.flip)

theorem d14_03 : Lane.Dir s 28 14 0 3 :=
  Lane.via (by decide) e4_03 e4_13
    (Lane.known (Lane.first s 0 0 1) e4_01)

theorem d14_30 : Lane.Dir s 28 14 3 0 :=
  Lane.via (by decide) e4_03.flip e4_02.flip
    (Lane.known (Lane.first s 0 3 2) e4_23.flip)

theorem d16_12 : Lane.Dir s 28 16 1 2 :=
  Lane.via (by decide) e10_12 e10_02
    (Lane.known (Lane.first s 0 1 0) e10_01.flip)

theorem d16_30 : Lane.Dir s 28 16 3 0 :=
  Lane.via (by decide) e10_03.flip e10_02.flip
    (Lane.known (Lane.first s 0 3 2) e10_23.flip)

theorem d17_03 : Lane.Dir s 28 17 0 3 :=
  Lane.via (by decide) e39_03 e39_13
    (Lane.known (Lane.first s 0 0 1) e39_01)

theorem d17_12 : Lane.Dir s 28 17 1 2 :=
  Lane.via (by decide) e39_12 e39_02
    (Lane.known (Lane.first s 0 1 0) e39_01.flip)

theorem d19_02 : Lane.Dir s 28 19 0 2 :=
  Lane.via (by decide) e17_02 e17_23.flip
    (Lane.known (Lane.first s 1 0 3) e17_03)

theorem d19_20 : Lane.Dir s 28 19 2 0 :=
  Lane.via (by decide) e17_02.flip e17_01.flip
    (Lane.known (Lane.first s 1 2 1) e17_12.flip)

theorem d20_20 : Lane.Dir s 28 20 2 0 :=
  Lane.via (by decide) e21_02.flip e21_01.flip
    (Lane.known (Lane.first s 1 2 1) e21_12.flip)

theorem d21_02 : Lane.Dir s 28 21 0 2 :=
  Lane.via (by decide) e9_02 e9_23.flip
    (Lane.known (Lane.first s 1 0 3) e9_03)

theorem d21_13 : Lane.Dir s 28 21 1 3 :=
  Lane.via (by decide) e9_13 e9_23
    (Lane.known (Lane.first s 1 1 2) e9_12)

theorem d21_20 : Lane.Dir s 28 21 2 0 :=
  Lane.via (by decide) e9_02.flip e9_01.flip
    (Lane.known (Lane.first s 1 2 1) e9_12.flip)

theorem d21_31 : Lane.Dir s 28 21 3 1 :=
  Lane.via (by decide) e9_13.flip e9_01
    (Lane.known (Lane.first s 1 3 0) e9_03.flip)

theorem d22_02 : Lane.Dir s 28 22 0 2 :=
  Lane.via (by decide) e20_02 e20_12
    (Lane.known (Lane.first s 0 0 1) e20_01)

theorem d22_13 : Lane.Dir s 28 22 1 3 :=
  Lane.via (by decide) e20_13 e20_03
    (Lane.known (Lane.first s 0 1 0) e20_01.flip)

theorem d24_13 : Lane.Dir s 28 24 1 3 :=
  Lane.via (by decide) e4_13 e4_03
    (Lane.known (Lane.first s 0 1 0) e4_01.flip)

theorem d24_20 : Lane.Dir s 28 24 2 0 :=
  Lane.via (by decide) e4_02.flip e4_03.flip
    (Lane.known (Lane.first s 0 2 3) e4_23)

theorem d25_02 : Lane.Dir s 28 25 0 2 :=
  Lane.via (by decide) e10_02 e10_12
    (Lane.known (Lane.first s 0 0 1) e10_01)

theorem d25_20 : Lane.Dir s 28 25 2 0 :=
  Lane.via (by decide) e10_02.flip e10_03.flip
    (Lane.known (Lane.first s 0 2 3) e10_23)

theorem d26_02 : Lane.Dir s 28 26 0 2 :=
  Lane.via (by decide) e39_02 e39_12
    (Lane.known (Lane.first s 0 0 1) e39_01)

theorem d26_13 : Lane.Dir s 28 26 1 3 :=
  Lane.via (by decide) e39_13 e39_03
    (Lane.known (Lane.first s 0 1 0) e39_01.flip)

theorem d3_01 : Lane.Dir s 43 3 0 1 :=
  Lane.via (by decide) e17_01 e17_12.flip
    (Lane.go (d19_02 s) e17_02)

theorem d3_23 : Lane.Dir s 43 3 2 3 :=
  Lane.via (by decide) e17_23 e17_03
    (Lane.go (d19_20 s) e17_02.flip)

theorem d7_23 : Lane.Dir s 43 7 2 3 :=
  Lane.via (by decide) e33_23 e33_13
    (Lane.go (d13_21 s) e33_12.flip)

theorem d7_32 : Lane.Dir s 43 7 3 2 :=
  Lane.via (by decide) e33_23.flip e33_02
    (Lane.go (d13_30 s) e33_03.flip)

theorem d16_03 : Lane.Dir s 43 16 0 3 :=
  Lane.via (by decide) e10_03 e10_23
    (Lane.go (d25_02 s) e10_02)

theorem d16_21 : Lane.Dir s 43 16 2 1 :=
  Lane.via (by decide) e10_12.flip e10_01
    (Lane.go (d25_20 s) e10_02.flip)

theorem d20_13 : Lane.Dir s 43 20 1 3 :=
  Lane.via (by decide) e33_13 e33_23
    (Lane.go (d13_12 s) e33_12)

theorem d22_20 : Lane.Dir s 43 22 2 0 :=
  Lane.via (by decide) e20_02.flip e20_01.flip
    (Lane.go (d13_21 s) e20_12.flip)

theorem d22_31 : Lane.Dir s 43 22 3 1 :=
  Lane.via (by decide) e20_13.flip e20_01
    (Lane.go (d13_30 s) e20_03.flip)

theorem d24_02 : Lane.Dir s 43 24 0 2 :=
  Lane.via (by decide) e4_02 e4_23.flip
    (Lane.go (d14_03 s) e4_03)

theorem d24_31 : Lane.Dir s 43 24 3 1 :=
  Lane.via (by decide) e4_13.flip e4_01
    (Lane.go (d14_30 s) e4_03.flip)

theorem d25_13 : Lane.Dir s 43 25 1 3 :=
  Lane.via (by decide) e42_13 e42_03
    (Lane.go (d5_10 s) e42_01.flip)

theorem d25_31 : Lane.Dir s 43 25 3 1 :=
  Lane.via (by decide) e42_13.flip e42_01
    (Lane.go (d16_30 s) e42_03.flip)

theorem d27_02 : Lane.Dir s 43 27 0 2 :=
  Lane.via (by decide) e33_02 e33_23.flip
    (Lane.go (d13_03 s) e33_03)

theorem d20_31 : Lane.Dir s 58 20 3 1 :=
  Lane.via (by decide) e33_13.flip e33_12.flip
    (Lane.go (d7_32 s) e33_23.flip)

theorem d27_20 : Lane.Dir s 58 27 2 0 :=
  Lane.via (by decide) e33_02.flip e33_03.flip
    (Lane.go (d7_23 s) e33_23)

theorem d14_12 : Lane.Dir s 61 14 1 2 :=
  Lane.via (by decide) e3_12 e3_02
    (Lane.link
      (Lane.known (Lane.first s 2 1 3) e3_13)
      (Lane.go (d14_30 s) e3_03.flip))

theorem d14_21 : Lane.Dir s 61 14 2 1 :=
  Lane.via (by decide) e3_12.flip e3_13.flip
    (Lane.link
      (Lane.known (Lane.first s 2 2 0) e3_02.flip)
      (Lane.go (d14_03 s) e3_03))

theorem d17_21 : Lane.Dir s 61 17 2 1 :=
  Lane.via (by decide) e11_12.flip e11_13.flip
    (Lane.link
      (Lane.known (Lane.first s 2 2 0) e11_02.flip)
      (Lane.go (d17_03 s) e11_03))

theorem d17_30 : Lane.Dir s 61 17 3 0 :=
  Lane.via (by decide) e11_03.flip e11_02.flip
    (Lane.link
      (Lane.known (Lane.first s 2 3 1) e11_13.flip)
      (Lane.go (d17_12 s) e11_12))

theorem d19_13 : Lane.Dir s 61 19 1 3 :=
  Lane.via (by decide) e18_13 e18_23
    (Lane.link
      (Lane.known (Lane.first s 0 1 0) e18_01.flip)
      (Lane.go (d19_02 s) e18_02))

theorem d19_31 : Lane.Dir s 61 19 3 1 :=
  Lane.via (by decide) e18_13.flip e18_01
    (Lane.link
      (Lane.known (Lane.first s 0 3 2) e18_23.flip)
      (Lane.go (d19_20 s) e18_02.flip))

theorem d6_23 : Lane.Dir s 76 6 2 3 :=
  Lane.via (by decide) e39_23 e39_13
    (Lane.go (d17_21 s) e39_12.flip)

theorem d6_32 : Lane.Dir s 76 6 3 2 :=
  Lane.via (by decide) e39_23.flip e39_02
    (Lane.go (d17_30 s) e39_03.flip)

theorem d15_12 : Lane.Dir s 76 15 1 2 :=
  Lane.via (by decide) e41_12 e41_02
    (Lane.link
      (Lane.go (d26_13 s) e41_13)
      (Lane.go (d16_30 s) e41_03.flip))

theorem d23_20 : Lane.Dir s 76 23 2 0 :=
  Lane.via (by decide) e23_02.flip e23_03.flip
    (Lane.link
      (Lane.go (d11_21 s) e23_12.flip)
      (Lane.go (d22_13 s) e23_13))

theorem d23_31 : Lane.Dir s 76 23 3 1 :=
  Lane.via (by decide) e22_13.flip e22_01
    (Lane.link
      (Lane.go (d9_32 s) e22_23.flip)
      (Lane.go (d24_20 s) e22_02.flip))

theorem d26_20 : Lane.Dir s 76 26 2 0 :=
  Lane.via (by decide) e39_02.flip e39_01.flip
    (Lane.go (d17_21 s) e39_12.flip)

theorem d26_31 : Lane.Dir s 76 26 3 1 :=
  Lane.via (by decide) e39_13.flip e39_01
    (Lane.go (d17_30 s) e39_03.flip)

theorem d28_20 : Lane.Dir s 76 28 2 0 :=
  Lane.via (by decide) e24_02.flip e24_03.flip
    (Lane.link
      (Lane.go (d11_21 s) e24_12.flip)
      (Lane.go (d24_13 s) e24_13))

theorem d20_02 : Lane.Dir s 91 20 0 2 :=
  Lane.via (by decide) e36_02 e36_23.flip
    (Lane.link
      (Lane.go (d9_01 s) e36_01)
      (Lane.go (d20_13 s) e36_13))

theorem d23_02 : Lane.Dir s 91 23 0 2 :=
  Lane.via (by decide) e23_02 e23_12
    (Lane.link
      (Lane.go (d11_03 s) e23_03)
      (Lane.go (d22_31 s) e23_13.flip))

theorem d23_13 : Lane.Dir s 91 23 1 3 :=
  Lane.via (by decide) e22_13 e22_23
    (Lane.link
      (Lane.go (d9_10 s) e22_01.flip)
      (Lane.go (d24_02 s) e22_02))

theorem d27_13 : Lane.Dir s 91 27 1 3 :=
  Lane.via (by decide) e45_13 e45_23
    (Lane.link
      (Lane.go (d4_10 s) e45_01.flip)
      (Lane.go (d27_02 s) e45_02))

theorem d28_02 : Lane.Dir s 91 28 0 2 :=
  Lane.via (by decide) e24_02 e24_12
    (Lane.link
      (Lane.go (d11_03 s) e24_03)
      (Lane.go (d24_31 s) e24_13.flip))

theorem d4_01 : Lane.Dir s 106 4 0 1 :=
  Lane.via (by decide) e21_01 e21_12.flip
    (Lane.go (d20_02 s) e21_02)

theorem d4_32 : Lane.Dir s 106 4 3 2 :=
  Lane.via (by decide) e46_23.flip e46_02
    (Lane.link
      (Lane.go (d20_31 s) e46_13.flip)
      (Lane.go (d4_10 s) e46_01.flip))

theorem d6_01 : Lane.Dir s 109 6 0 1 :=
  Lane.via (by decide) e5_01 e5_13.flip
    (Lane.link
      (Lane.known (Lane.first s 2 0 2) e5_02)
      (Lane.go (d6_23 s) e5_23))

theorem d6_10 : Lane.Dir s 109 6 1 0 :=
  Lane.via (by decide) e5_01.flip e5_02.flip
    (Lane.link
      (Lane.known (Lane.first s 2 1 3) e5_13)
      (Lane.go (d6_32 s) e5_23.flip))

theorem d15_30 : Lane.Dir s 109 15 3 0 :=
  Lane.via (by decide) e6_03.flip e6_02.flip
    (Lane.link
      (Lane.known (Lane.first s 2 3 1) e6_13.flip)
      (Lane.go (d15_12 s) e6_12))

theorem d28_13 : Lane.Dir s 109 28 1 3 :=
  Lane.via (by decide) e15_13 e15_03
    (Lane.link
      (Lane.known (Lane.first s 1 1 2) e15_12)
      (Lane.go (d28_20 s) e15_02.flip))

theorem d10_21 : Lane.Dir s 124 10 2 1 :=
  Lane.via (by decide) e48_12.flip e48_13.flip
    (Lane.link
      (Lane.go (d28_20 s) e48_02.flip)
      (Lane.go (d12_03 s) e48_03))

theorem d18_03 : Lane.Dir s 124 18 0 3 :=
  Lane.via (by decide) e30_03 e30_13
    (Lane.link
      (Lane.go (d24_02 s) e30_02)
      (Lane.go (d14_21 s) e30_12.flip))

theorem d18_30 : Lane.Dir s 124 18 3 0 :=
  Lane.via (by decide) e30_03.flip e30_02.flip
    (Lane.link
      (Lane.go (d24_31 s) e30_13.flip)
      (Lane.go (d14_12 s) e30_12))

theorem d28_31 : Lane.Dir s 124 28 3 1 :=
  Lane.via (by decide) e15_13.flip e15_12.flip
    (Lane.link
      (Lane.known (Lane.first s 1 3 0) e15_03.flip)
      (Lane.go (d28_02 s) e15_02))

theorem d4_23 : Lane.Dir s 139 4 2 3 :=
  Lane.via (by decide) e46_23 e46_13
    (Lane.link
      (Lane.known (Lane.first s 2 2 0) e46_02.flip)
      (Lane.go (d4_01 s) e46_01))

theorem d15_21 : Lane.Dir s 139 15 2 1 :=
  Lane.via (by decide) e41_12.flip e41_13.flip
    (Lane.link
      (Lane.go (d26_20 s) e41_02.flip)
      (Lane.go (d16_03 s) e41_03))

theorem d27_31 : Lane.Dir s 139 27 3 1 :=
  Lane.via (by decide) e26_13.flip e26_01
    (Lane.link
      (Lane.go (d6_32 s) e26_23.flip)
      (Lane.go (d22_20 s) e26_02.flip))

theorem d10_03 : Lane.Dir s 157 10 0 3 :=
  Lane.via (by decide) e16_03 e16_13
    (Lane.link
      (Lane.known (Lane.first s 2 0 2) e16_02)
      (Lane.go (d10_21 s) e16_12.flip))

theorem d10_12 : Lane.Dir s 157 10 1 2 :=
  Lane.via (by decide) e48_12 e48_02
    (Lane.link
      (Lane.go (d28_13 s) e48_13)
      (Lane.go (d12_30 s) e48_03.flip))

theorem d18_12 : Lane.Dir s 157 18 1 2 :=
  Lane.via (by decide) e19_12 e19_02
    (Lane.link
      (Lane.known (Lane.first s 2 1 3) e19_13)
      (Lane.go (d18_30 s) e19_03.flip))

theorem d18_21 : Lane.Dir s 157 18 2 1 :=
  Lane.via (by decide) e19_12.flip e19_13.flip
    (Lane.link
      (Lane.known (Lane.first s 2 2 0) e19_02.flip)
      (Lane.go (d18_03 s) e19_03))

theorem d10_30 : Lane.Dir s 172 10 3 0 :=
  Lane.via (by decide) e49_03.flip e49_01.flip
    (Lane.link
      (Lane.go (d8_32 s) e49_23.flip)
      (Lane.go (d10_21 s) e49_12.flip))

theorem d15_03 : Lane.Dir s 172 15 0 3 :=
  Lane.via (by decide) e6_03 e6_13
    (Lane.link
      (Lane.known (Lane.first s 2 0 2) e6_02)
      (Lane.go (d15_21 s) e6_12.flip))

theorem c5_01 : s.Cross 23 5 0 1 :=
  Lane.cross (d5_01 s) (d5_10 s) (by decide) (by decide)

theorem c7_01 : s.Cross 23 7 0 1 :=
  Lane.cross (d7_01 s) (d7_10 s) (by decide) (by decide)

theorem c8_01 : s.Cross 23 8 0 1 :=
  Lane.cross (d8_01 s) (d8_10 s) (by decide) (by decide)

theorem c9_01 : s.Cross 23 9 0 1 :=
  Lane.cross (d9_01 s) (d9_10 s) (by decide) (by decide)

theorem c19_02 : s.Cross 23 19 0 2 :=
  Lane.cross (d19_02 s) (d19_20 s) (by decide) (by decide)

theorem c21_02 : s.Cross 23 21 0 2 :=
  Lane.cross (d21_02 s) (d21_20 s) (by decide) (by decide)

theorem c25_02 : s.Cross 23 25 0 2 :=
  Lane.cross (d25_02 s) (d25_20 s) (by decide) (by decide)

theorem c14_03 : s.Cross 23 14 0 3 :=
  Lane.cross (d14_03 s) (d14_30 s) (by decide) (by decide)

theorem c13_03 : s.Cross 23 13 0 3 :=
  Lane.cross (d13_03 s) (d13_30 s) (by decide) (by decide)

theorem c12_03 : s.Cross 23 12 0 3 :=
  Lane.cross (d12_03 s) (d12_30 s) (by decide) (by decide)

theorem c11_03 : s.Cross 23 11 0 3 :=
  Lane.cross (d11_03 s) (d11_30 s) (by decide) (by decide)

theorem c11_12 : s.Cross 23 11 1 2 :=
  Lane.cross (d11_12 s) (d11_21 s) (by decide) (by decide)

theorem c12_12 : s.Cross 23 12 1 2 :=
  Lane.cross (d12_12 s) (d12_21 s) (by decide) (by decide)

theorem c13_12 : s.Cross 23 13 1 2 :=
  Lane.cross (d13_12 s) (d13_21 s) (by decide) (by decide)

theorem c21_13 : s.Cross 23 21 1 3 :=
  Lane.cross (d21_13 s) (d21_31 s) (by decide) (by decide)

theorem c5_23 : s.Cross 23 5 2 3 :=
  Lane.cross (d5_23 s) (d5_32 s) (by decide) (by decide)

theorem c8_23 : s.Cross 23 8 2 3 :=
  Lane.cross (d8_23 s) (d8_32 s) (by decide) (by decide)

theorem c9_23 : s.Cross 23 9 2 3 :=
  Lane.cross (d9_23 s) (d9_32 s) (by decide) (by decide)

theorem c3_01 : s.Cross 29 3 0 1 :=
  Lane.cross (d3_01 s) (d3_10 s) (by decide) (by decide)

theorem c22_02 : s.Cross 29 22 0 2 :=
  Lane.cross (d22_02 s) (d22_20 s) (by decide) (by decide)

theorem c24_02 : s.Cross 29 24 0 2 :=
  Lane.cross (d24_02 s) (d24_20 s) (by decide) (by decide)

theorem c16_03 : s.Cross 29 16 0 3 :=
  Lane.cross (d16_03 s) (d16_30 s) (by decide) (by decide)

theorem c16_12 : s.Cross 29 16 1 2 :=
  Lane.cross (d16_12 s) (d16_21 s) (by decide) (by decide)

theorem c24_13 : s.Cross 29 24 1 3 :=
  Lane.cross (d24_13 s) (d24_31 s) (by decide) (by decide)

theorem c22_13 : s.Cross 29 22 1 3 :=
  Lane.cross (d22_13 s) (d22_31 s) (by decide) (by decide)

theorem c3_23 : s.Cross 29 3 2 3 :=
  Lane.cross (d3_23 s) (d3_32 s) (by decide) (by decide)

theorem c25_13 : s.Cross 33 25 1 3 :=
  Lane.cross (d25_13 s) (d25_31 s) (by decide) (by decide)

theorem c7_23 : s.Cross 33 7 2 3 :=
  Lane.cross (d7_23 s) (d7_32 s) (by decide) (by decide)

theorem c14_12 : s.Cross 46 14 1 2 :=
  Lane.cross (d14_12 s) (d14_21 s) (by decide) (by decide)

theorem c19_13 : s.Cross 46 19 1 3 :=
  Lane.cross (d19_13 s) (d19_31 s) (by decide) (by decide)

theorem c27_02 : s.Cross 39 27 0 2 :=
  Lane.cross (d27_02 s) (d27_20 s) (by decide) (by decide)

theorem c20_13 : s.Cross 39 20 1 3 :=
  Lane.cross (d20_13 s) (d20_31 s) (by decide) (by decide)

theorem c20_02 : s.Cross 51 20 0 2 :=
  Lane.cross (d20_02 s) (d20_20 s) (by decide) (by decide)

theorem c23_02 : s.Cross 62 23 0 2 :=
  Lane.cross (d23_02 s) (d23_20 s) (by decide) (by decide)

theorem c28_02 : s.Cross 62 28 0 2 :=
  Lane.cross (d28_02 s) (d28_20 s) (by decide) (by decide)

theorem c23_13 : s.Cross 62 23 1 3 :=
  Lane.cross (d23_13 s) (d23_31 s) (by decide) (by decide)

theorem c4_01 : s.Cross 58 4 0 1 :=
  Lane.cross (d4_01 s) (d4_10 s) (by decide) (by decide)

theorem c18_03 : s.Cross 91 18 0 3 :=
  Lane.cross (d18_03 s) (d18_30 s) (by decide) (by decide)

theorem c28_13 : s.Cross 86 28 1 3 :=
  Lane.cross (d28_13 s) (d28_31 s) (by decide) (by decide)

theorem c4_23 : s.Cross 90 4 2 3 :=
  Lane.cross (d4_23 s) (d4_32 s) (by decide) (by decide)

theorem c10_12 : s.Cross 103 10 1 2 :=
  Lane.cross (d10_12 s) (d10_21 s) (by decide) (by decide)

theorem c18_12 : s.Cross 114 18 1 2 :=
  Lane.cross (d18_12 s) (d18_21 s) (by decide) (by decide)

theorem c27_13 : s.Cross 86 27 1 3 :=
  Lane.cross (d27_13 s) (d27_31 s) (by decide) (by decide)

theorem c6_01 : s.Cross 80 6 0 1 :=
  Lane.cross (d6_01 s) (d6_10 s) (by decide) (by decide)

theorem c10_03 : s.Cross 119 10 0 3 :=
  Lane.cross (d10_03 s) (d10_30 s) (by decide) (by decide)

theorem c6_23 : s.Cross 57 6 2 3 :=
  Lane.cross (d6_23 s) (d6_32 s) (by decide) (by decide)

theorem c26_02 : s.Cross 43 26 0 2 :=
  Lane.cross (d26_02 s) (d26_20 s) (by decide) (by decide)

theorem c17_03 : s.Cross 37 17 0 3 :=
  Lane.cross (d17_03 s) (d17_30 s) (by decide) (by decide)

theorem c17_12 : s.Cross 37 17 1 2 :=
  Lane.cross (d17_12 s) (d17_21 s) (by decide) (by decide)

theorem c26_13 : s.Cross 43 26 1 3 :=
  Lane.cross (d26_13 s) (d26_31 s) (by decide) (by decide)

theorem c15_12 : s.Cross 82 15 1 2 :=
  Lane.cross (d15_12 s) (d15_21 s) (by decide) (by decide)

theorem c15_03 : s.Cross 105 15 0 3 :=
  Lane.cross (d15_03 s) (d15_30 s) (by decide) (by decide)

end
end MIPStar.Connes.Phase3Gap.LaneSaber
