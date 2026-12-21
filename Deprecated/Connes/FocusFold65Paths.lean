import Deprecated.Connes.FocusWitness
import Connes.Fold65Edges

/-! FOCUS §4. Paths of Fold65 with the stronger error estimate.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Fold65.Fine
open Square Win Crown
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem c7_01 : s.Cross 100 7 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e11_01 e11_12.flip
      (s.first 2 0 2) e11_02)
    (Attempt.via_one (by decide) e11_01.flip e11_03.flip
      (s.first 2 1 3) e11_13)

theorem c8_01 : s.Cross 100 8 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e6_01 e6_13.flip
      (s.first 1 0 3) e6_03)
    (Attempt.via_one (by decide) e6_01.flip e6_02.flip
      (s.first 1 1 2) e6_12)

theorem c10_01 : s.Cross 100 10 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e3_01 e3_13.flip
      (s.first 1 0 3) e3_03)
    (Attempt.via_one (by decide) e40_01.flip e40_03.flip
      (s.first 2 1 3) e40_13)

theorem c11_01 : s.Cross 100 11 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e8_01 e8_12.flip
      (s.first 2 0 2) e8_02)
    (Attempt.via_one (by decide) e8_01.flip e8_03.flip
      (s.first 2 1 3) e8_13)

theorem c13_01 : s.Cross 100 13 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e14_01 e14_12.flip
      (s.first 2 0 2) e14_02)
    (Attempt.via_one (by decide) e14_01.flip e14_03.flip
      (s.first 2 1 3) e14_13)

theorem c35_02 : s.Cross 100 35 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e19_02 e19_23.flip
      (s.first 1 0 3) e19_03)
    (Attempt.via_one (by decide) e19_02.flip e19_01.flip
      (s.first 1 2 1) e19_12.flip)

theorem c36_02 : s.Cross 100 36 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e10_02 e10_12
      (s.first 0 0 1) e10_01)
    (Attempt.via_one (by decide) e10_02.flip e10_03.flip
      (s.first 0 2 3) e10_23)

theorem c37_02 : s.Cross 100 37 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e9_02 e9_12
      (s.first 0 0 1) e9_01)
    (Attempt.via_one (by decide) e9_02.flip e9_03.flip
      (s.first 0 2 3) e9_23)

theorem c38_02 : s.Cross 100 38 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e6_02 e6_23.flip
      (s.first 1 0 3) e6_03)
    (Attempt.via_one (by decide) e6_02.flip e6_01.flip
      (s.first 1 2 1) e6_12.flip)

theorem c39_02 : s.Cross 100 39 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e4_02 e4_12
      (s.first 0 0 1) e4_01)
    (Attempt.via_one (by decide) e4_02.flip e4_03.flip
      (s.first 0 2 3) e4_23)

theorem c42_02 : s.Cross 100 42 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e15_02 e15_12
      (s.first 0 0 1) e15_01)
    (Attempt.via_one (by decide) e15_02.flip e15_03.flip
      (s.first 0 2 3) e15_23)

theorem c43_02 : s.Cross 100 43 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e16_02 e16_23.flip
      (s.first 1 0 3) e16_03)
    (Attempt.via_one (by decide) e16_02.flip e16_01.flip
      (s.first 1 2 1) e16_12.flip)

theorem c24_03 : s.Cross 100 24 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e10_03 e10_13
      (s.first 0 0 1) e10_01)
    (Attempt.via_one (by decide) e10_03.flip e10_02.flip
      (s.first 0 3 2) e10_23.flip)

theorem c25_03 : s.Cross 100 25 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e9_03 e9_13
      (s.first 0 0 1) e9_01)
    (Attempt.via_one (by decide) e9_03.flip e9_02.flip
      (s.first 0 3 2) e9_23.flip)

theorem c28_03 : s.Cross 100 28 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e36_03 e36_23
      (s.first 2 0 2) e36_02)
    (Attempt.via_one (by decide) e4_03.flip e4_02.flip
      (s.first 0 3 2) e4_23.flip)

theorem c26_03 : s.Cross 100 26 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e7_03 e7_13
      (s.first 0 0 1) e7_01)
    (Attempt.via_one (by decide) e7_03.flip e7_02.flip
      (s.first 0 3 2) e7_23.flip)

theorem c18_03 : s.Cross 100 18 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e58_03 e58_23
      (s.first 2 0 2) e58_02)
    (Attempt.via_one (by decide) e23_03.flip e23_01.flip
      (s.first 2 3 1) e23_13.flip)

theorem c20_03 : s.Cross 100 20 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e20_03 e20_23
      (s.first 2 0 2) e20_02)
    (Attempt.via_one (by decide) e20_03.flip e20_01.flip
      (s.first 2 3 1) e20_13.flip)

theorem c32_03 : s.Cross 100 32 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e21_03 e21_23
      (s.first 2 0 2) e21_02)
    (Attempt.via_one (by decide) e21_03.flip e21_01.flip
      (s.first 2 3 1) e21_13.flip)

theorem c24_12 : s.Cross 100 24 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e10_12 e10_02
      (s.first 0 1 0) e10_01.flip)
    (Attempt.via_one (by decide) e10_12.flip e10_13.flip
      (s.first 0 2 3) e10_23)

theorem c25_12 : s.Cross 100 25 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e9_12 e9_02
      (s.first 0 1 0) e9_01.flip)
    (Attempt.via_one (by decide) e9_12.flip e9_13.flip
      (s.first 0 2 3) e9_23)

theorem c26_12 : s.Cross 100 26 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e8_12 e8_23.flip
      (s.first 2 1 3) e8_13)
    (Attempt.via_one (by decide) e8_12.flip e8_01
      (s.first 2 2 0) e8_02.flip)

theorem c28_12 : s.Cross 100 28 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e4_12 e4_02
      (s.first 0 1 0) e4_01.flip)
    (Attempt.via_one (by decide) e36_12.flip e36_01
      (s.first 2 2 0) e36_02.flip)

theorem c35_13 : s.Cross 100 35 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e18_13 e18_03
      (s.first 0 1 0) e18_01.flip)
    (Attempt.via_one (by decide) e18_13.flip e18_12.flip
      (s.first 0 3 2) e18_23.flip)

theorem c36_13 : s.Cross 100 36 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e10_13 e10_03
      (s.first 0 1 0) e10_01.flip)
    (Attempt.via_one (by decide) e10_13.flip e10_12.flip
      (s.first 0 3 2) e10_23.flip)

theorem c43_13 : s.Cross 100 43 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e9_13 e9_03
      (s.first 0 1 0) e9_01.flip)
    (Attempt.via_one (by decide) e9_13.flip e9_12.flip
      (s.first 0 3 2) e9_23.flip)

theorem c37_13 : s.Cross 100 37 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e3_13 e3_23
      (s.first 1 1 2) e3_12)
    (Attempt.via_one (by decide) e3_13.flip e3_01
      (s.first 1 3 0) e3_03.flip)

theorem c38_13 : s.Cross 100 38 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e6_13 e6_23
      (s.first 1 1 2) e6_12)
    (Attempt.via_one (by decide) e6_13.flip e6_01
      (s.first 1 3 0) e6_03.flip)

theorem c42_13 : s.Cross 100 42 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e13_13 e13_23
      (s.first 1 1 2) e13_12)
    (Attempt.via_one (by decide) e13_13.flip e13_01
      (s.first 1 3 0) e13_03.flip)

theorem c7_23 : s.Cross 100 7 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e17_23 e17_03
      (s.first 2 2 0) e17_02.flip)
    (Attempt.via_one (by decide) e17_23.flip e17_12
      (s.first 2 3 1) e17_13.flip)

theorem c4_23 : s.Cross 100 4 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e12_23 e12_13
      (s.first 1 2 1) e12_12.flip)
    (Attempt.via_one (by decide) e12_23.flip e12_02
      (s.first 1 3 0) e12_03.flip)

theorem c13_23 : s.Cross 100 13 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e5_23 e5_13
      (s.first 1 2 1) e5_12.flip)
    (Attempt.via_one (by decide) e5_23.flip e5_02
      (s.first 1 3 0) e5_03.flip)

theorem c10_23 : s.Cross 100 10 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e3_23 e3_13
      (s.first 1 2 1) e3_12.flip)
    (Attempt.via_one (by decide) e23_23.flip e23_12
      (s.first 2 3 1) e23_13.flip)

theorem c8_23 : s.Cross 100 8 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e6_23 e6_13
      (s.first 1 2 1) e6_12.flip)
    (Attempt.via_one (by decide) e6_23.flip e6_02
      (s.first 1 3 0) e6_03.flip)

theorem c11_23 : s.Cross 100 11 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e8_23 e8_03
      (s.first 2 2 0) e8_02.flip)
    (Attempt.via_one (by decide) e8_23.flip e8_12
      (s.first 2 3 1) e8_13.flip)

theorem c16_23 : s.Cross 100 16 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e21_23 e21_03
      (s.first 2 2 0) e21_02.flip)
    (Attempt.via_one (by decide) e22_23.flip e22_02
      (s.first 1 3 0) e22_03.flip)

theorem c4_01 : s.Cross 160 4 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e44_01 e44_12.flip
      (c38_02 s) e44_02)
    (Attempt.via_one (by decide) e44_01.flip e44_03.flip
      (s.first 2 1 3) e44_13)

theorem c5_01 : s.Cross 160 5 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e19_01 e19_12.flip
      (c35_02 s) e19_02)
    (Attempt.via_one (by decide) e19_01.flip e19_02.flip
      (s.first 1 1 2) e19_12)

theorem c6_01 : s.Cross 160 6 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e13_01 e13_13.flip
      (s.first 1 0 3) e13_03)
    (Attempt.via_one (by decide) e13_01.flip e13_03.flip
      (c42_13 s) e13_13)

theorem c9_01 : s.Cross 160 9 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e36_01 e36_12.flip
      (s.first 2 0 2) e36_02)
    (Attempt.via_one (by decide) e36_01.flip e36_02.flip
      (c28_12 s) e36_12)

theorem c12_01 : s.Cross 160 12 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e23_01 e23_13.flip
      (c18_03 s) e23_03)
    (Attempt.via_one (by decide) e23_01.flip e23_03.flip
      (s.first 2 1 3) e23_13)

theorem c14_01 : s.Cross 160 14 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e16_01 e16_12.flip
      (c43_02 s) e16_02)
    (Attempt.via_one (by decide) e16_01.flip e16_02.flip
      (s.first 1 1 2) e16_12)

theorem c15_01 : s.Cross 160 15 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e20_01 e20_13.flip
      (c20_03 s) e20_03)
    (Attempt.via_one (by decide) e20_01.flip e20_03.flip
      (s.first 2 1 3) e20_13)

theorem c16_01 : s.Cross 160 16 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e21_01 e21_13.flip
      (c32_03 s) e21_03)
    (Attempt.via_one (by decide) e21_01.flip e21_03.flip
      (s.first 2 1 3) e21_13)

theorem c34_02 : s.Cross 160 34 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e22_02 e22_23.flip
      (s.first 1 0 3) e22_03)
    (Attempt.via_one (by decide) e22_02.flip e22_03.flip
      (c16_23 s) e22_23)

theorem c40_02 : s.Cross 160 40 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e7_02 e7_23.flip
      (c26_03 s) e7_03)
    (Attempt.via_one (by decide) e7_02.flip e7_03.flip
      (s.first 0 2 3) e7_23)

theorem c41_02 : s.Cross 160 41 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e12_02 e12_23.flip
      (s.first 1 0 3) e12_03)
    (Attempt.via_one (by decide) e12_02.flip e12_03.flip
      (c4_23 s) e12_23)

theorem c44_02 : s.Cross 160 44 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e34_02 e34_23.flip
      (c32_03 s) e34_03)
    (Attempt.via_one (by decide) e34_02.flip e34_01.flip
      (s.first 1 2 1) e34_12.flip)

theorem c30_03 : s.Cross 160 30 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e44_03 e44_23
      (c38_02 s) e44_02)
    (Attempt.via_one (by decide) e44_03.flip e44_01.flip
      (s.first 2 3 1) e44_13.flip)

theorem c22_03 : s.Cross 160 22 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e18_03 e18_13
      (s.first 0 0 1) e18_01)
    (Attempt.via_one (by decide) e18_03.flip e18_01.flip
      (c35_13 s).flip e18_13.flip)

theorem c21_03 : s.Cross 160 21 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e17_03 e17_23
      (s.first 2 0 2) e17_02)
    (Attempt.via_one (by decide) e17_03.flip e17_02.flip
      (c7_23 s).flip e17_23.flip)

theorem c29_03 : s.Cross 160 29 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e11_03 e11_13
      (c7_01 s) e11_01)
    (Attempt.via_one (by decide) e11_03.flip e11_01.flip
      (s.first 2 3 1) e11_13.flip)

theorem c27_03 : s.Cross 160 27 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e40_03 e40_13
      (c10_01 s) e40_01)
    (Attempt.via_one (by decide) e40_03.flip e40_01.flip
      (s.first 2 3 1) e40_13.flip)

theorem c23_03 : s.Cross 160 23 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e14_03 e14_13
      (c13_01 s) e14_01)
    (Attempt.via_one (by decide) e14_03.flip e14_01.flip
      (s.first 2 3 1) e14_13.flip)

theorem c31_03 : s.Cross 160 31 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e15_03 e15_23
      (c42_02 s) e15_02)
    (Attempt.via_one (by decide) e15_03.flip e15_02.flip
      (s.first 0 3 2) e15_23.flip)

theorem c22_12 : s.Cross 160 22 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e18_12 e18_23.flip
      (c35_13 s) e18_13)
    (Attempt.via_one (by decide) e18_12.flip e18_13.flip
      (s.first 0 2 3) e18_23)

theorem c23_12 : s.Cross 160 23 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e14_12 e14_02
      (c13_01 s).flip e14_01.flip)
    (Attempt.via_one (by decide) e14_12.flip e14_01
      (s.first 2 2 0) e14_02.flip)

theorem c27_12 : s.Cross 160 27 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e23_12 e23_23.flip
      (s.first 2 1 3) e23_13)
    (Attempt.via_one (by decide) e23_12.flip e23_13.flip
      (c10_23 s) e23_23)

theorem c29_12 : s.Cross 160 29 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e11_12 e11_02
      (c7_01 s).flip e11_01.flip)
    (Attempt.via_one (by decide) e11_12.flip e11_01
      (s.first 2 2 0) e11_02.flip)

theorem c30_12 : s.Cross 160 30 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e44_12 e44_23.flip
      (s.first 2 1 3) e44_13)
    (Attempt.via_one (by decide) e44_12.flip e44_01
      (c38_02 s).flip e44_02.flip)

theorem c31_12 : s.Cross 160 31 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e15_12 e15_02
      (s.first 0 1 0) e15_01.flip)
    (Attempt.via_one (by decide) e15_12.flip e15_01
      (c42_02 s).flip e15_02.flip)

theorem c32_12 : s.Cross 160 32 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e17_12 e17_23.flip
      (s.first 2 1 3) e17_13)
    (Attempt.via_one (by decide) e17_12.flip e17_13.flip
      (c7_23 s) e17_23)

theorem c33_13 : s.Cross 160 33 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e12_13 e12_23
      (s.first 1 1 2) e12_12)
    (Attempt.via_one (by decide) e12_13.flip e12_12.flip
      (c4_23 s).flip e12_23.flip)

theorem c39_13 : s.Cross 160 39 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e5_13 e5_23
      (s.first 1 1 2) e5_12)
    (Attempt.via_one (by decide) e5_13.flip e5_12.flip
      (c13_23 s).flip e5_23.flip)

theorem c40_13 : s.Cross 160 40 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e7_13 e7_03
      (s.first 0 1 0) e7_01.flip)
    (Attempt.via_one (by decide) e7_13.flip e7_01
      (c26_03 s).flip e7_03.flip)

theorem c34_13 : s.Cross 160 34 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e22_13 e22_23
      (s.first 1 1 2) e22_12)
    (Attempt.via_one (by decide) e22_13.flip e22_12.flip
      (c16_23 s).flip e22_23.flip)

theorem c14_23 : s.Cross 160 14 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e16_23 e16_03
      (c43_02 s).flip e16_02.flip)
    (Attempt.via_one (by decide) e16_23.flip e16_02
      (s.first 1 3 0) e16_03.flip)

theorem c9_23 : s.Cross 160 9 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e36_23 e36_03
      (s.first 2 2 0) e36_02.flip)
    (Attempt.via_one (by decide) e36_23.flip e36_02
      (c28_03 s).flip e36_03.flip)

theorem c12_23 : s.Cross 160 12 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e58_23 e58_03
      (s.first 2 2 0) e58_02.flip)
    (Attempt.via_one (by decide) e58_23.flip e58_02
      (c18_03 s).flip e58_03.flip)

theorem c6_23 : s.Cross 160 6 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e13_23 e13_13
      (s.first 1 2 1) e13_12.flip)
    (Attempt.via_one (by decide) e13_23.flip e13_12
      (c42_13 s).flip e13_13.flip)

theorem c5_23 : s.Cross 160 5 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e19_23 e19_03
      (c35_02 s).flip e19_02.flip)
    (Attempt.via_one (by decide) e19_23.flip e19_02
      (s.first 1 3 0) e19_03.flip)

theorem c15_23 : s.Cross 160 15 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e20_23 e20_03
      (s.first 2 2 0) e20_02.flip)
    (Attempt.via_one (by decide) e20_23.flip e20_02
      (c20_03 s).flip e20_03.flip)

theorem c33_02 : s.Cross 220 33 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e46_02 e46_12
      (s.first 0 0 1) e46_01)
    (Attempt.via_one (by decide) e46_02.flip e46_03.flip
      (c6_23 s) e46_23)

theorem c19_03 : s.Cross 220 19 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e46_03 e46_13
      (s.first 0 0 1) e46_01)
    (Attempt.via_one (by decide) e46_03.flip e46_01.flip
      (c33_13 s).flip e46_13.flip)

theorem c19_12 : s.Cross 220 19 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e46_12 e46_02
      (s.first 0 1 0) e46_01.flip)
    (Attempt.via_one (by decide) e46_12.flip e46_13.flip
      (c6_23 s) e46_23)

theorem c20_12 : s.Cross 220 20 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e40_12 e40_02
      (c10_01 s).flip e40_01.flip)
    (Attempt.via_one (by decide) e40_12.flip e40_01
      (c37_02 s).flip e40_02.flip)

theorem c41_13 : s.Cross 220 41 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e48_13 e48_23
      (s.first 1 1 2) e48_12)
    (Attempt.via_one (by decide) e48_13.flip e48_01
      (c23_03 s).flip e48_03.flip)

theorem c44_13 : s.Cross 220 44 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e60_13 e60_23
      (c32_12 s) e60_12)
    (Attempt.via_one (by decide) e60_13.flip e60_01
      (s.first 1 3 0) e60_03.flip)

theorem c18_12 : s.Cross 260 18 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e58_12 e58_23.flip
      (c43_13 s) e58_13)
    (Attempt.via_two (by decide) e58_12.flip e58_13.flip
      (s.first 2 2 0) e58_02.flip
      (c18_03 s) e58_03)

theorem c3_01 : s.Cross 280 3 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e60_01 e60_13.flip
      (s.first 1 0 3) e60_03)
    (Attempt.via_one (by decide) e60_01.flip e60_03.flip
      (c44_13 s) e60_13)

theorem c17_23 : s.Cross 280 17 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e48_23 e48_13
      (s.first 1 2 1) e48_12.flip)
    (Attempt.via_one (by decide) e48_23.flip e48_12
      (c41_13 s).flip e48_13.flip)

theorem c17_01 : s.Cross 400 17 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e48_01 e48_13.flip
      (c23_03 s) e48_03)
    (Attempt.via_one (by decide) e48_01.flip e48_03.flip
      (c41_13 s) e48_13)

theorem c3_23 : s.Cross 400 3 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e60_23 e60_13
      (c32_12 s).flip e60_12.flip)
    (Attempt.via_one (by decide) e60_23.flip e60_12
      (c44_13 s).flip e60_13.flip)

theorem c21_12 : s.Cross 420 21 1 2 := Attempt.joint
    (Attempt.via_two (by decide) e56_12 e56_02
      (c38_13 s) e56_13
      (c18_03 s).flip e56_03.flip)
    (Attempt.via_two (by decide) e56_12.flip e56_13.flip
      (c38_02 s).flip e56_02.flip
      (c18_03 s) e56_03)

end
end MIPStar.Connes.Fold65.Fine
