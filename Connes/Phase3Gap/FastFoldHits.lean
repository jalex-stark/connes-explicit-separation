import Connes.Phase3Gap.FastFoldPaths

/-! Reprice the existing Fold65 axes with their individual costs. -/
namespace MIPStar.Connes.Phase3Gap.FastFold
open Square Win Crown Fold65
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem h3_01 : s.Hit ((29:ℕ)*ε) 3 10 0 1 false :=
  Quick.hit (c10_01 s) e3_01 (by decide)

theorem h3_13 : s.Hit ((34:ℕ)*ε) 3 37 1 3 false :=
  Quick.hit (c37_13 s) e3_13 (by decide)

theorem h3_23 : s.Hit ((34:ℕ)*ε) 3 10 2 3 false :=
  Quick.hit (c10_23 s) e3_23 (by decide)

theorem h4_02 : s.Hit ((29:ℕ)*ε) 4 39 0 2 false :=
  Quick.hit (c39_02 s) e4_02 (by decide)

theorem h4_03 : s.Hit ((29:ℕ)*ε) 4 28 0 3 false :=
  Quick.hit (c28_03 s) e4_03 (by decide)

theorem h4_12 : s.Hit ((34:ℕ)*ε) 4 28 1 2 false :=
  Quick.hit (c28_12 s) e4_12 (by decide)

theorem h5_02 : s.Hit ((29:ℕ)*ε) 5 39 0 2 false :=
  Quick.hit (c39_02 s) e5_02 (by decide)

theorem h5_13 : s.Hit ((46:ℕ)*ε) 5 39 1 3 false :=
  Quick.hit (c39_13 s) e5_13 (by decide)

theorem h5_23 : s.Hit ((34:ℕ)*ε) 5 13 2 3 false :=
  Quick.hit (c13_23 s) e5_23 (by decide)

theorem h6_01 : s.Hit ((29:ℕ)*ε) 6 8 0 1 false :=
  Quick.hit (c8_01 s) e6_01 (by decide)

theorem h6_13 : s.Hit ((34:ℕ)*ε) 6 38 1 3 false :=
  Quick.hit (c38_13 s) e6_13 (by decide)

theorem h6_02 : s.Hit ((29:ℕ)*ε) 6 38 0 2 false :=
  Quick.hit (c38_02 s) e6_02 (by decide)

theorem h6_23 : s.Hit ((34:ℕ)*ε) 6 8 2 3 false :=
  Quick.hit (c8_23 s) e6_23 (by decide)

theorem h7_02 : s.Hit ((41:ℕ)*ε) 7 40 0 2 false :=
  Quick.hit (c40_02 s) e7_02 (by decide)

theorem h7_03 : s.Hit ((29:ℕ)*ε) 7 26 0 3 false :=
  Quick.hit (c26_03 s) e7_03 (by decide)

theorem h7_13 : s.Hit ((46:ℕ)*ε) 7 40 1 3 false :=
  Quick.hit (c40_13 s) e7_13 (by decide)

theorem h8_01 : s.Hit ((29:ℕ)*ε) 8 11 0 1 false :=
  Quick.hit (c11_01 s) e8_01 (by decide)

theorem h8_03 : s.Hit ((29:ℕ)*ε) 8 26 0 3 false :=
  Quick.hit (c26_03 s) e8_03 (by decide)

theorem h8_12 : s.Hit ((34:ℕ)*ε) 8 26 1 2 false :=
  Quick.hit (c26_12 s) e8_12 (by decide)

theorem h8_23 : s.Hit ((34:ℕ)*ε) 8 11 2 3 false :=
  Quick.hit (c11_23 s) e8_23 (by decide)

theorem h9_02 : s.Hit ((29:ℕ)*ε) 9 37 0 2 false :=
  Quick.hit (c37_02 s) e9_02 (by decide)

theorem h9_12 : s.Hit ((34:ℕ)*ε) 9 25 1 2 false :=
  Quick.hit (c25_12 s) e9_12 (by decide)

theorem h9_03 : s.Hit ((29:ℕ)*ε) 9 25 0 3 false :=
  Quick.hit (c25_03 s) e9_03 (by decide)

theorem h9_13 : s.Hit ((34:ℕ)*ε) 9 43 1 3 false :=
  Quick.hit (c43_13 s) e9_13 (by decide)

theorem h10_02 : s.Hit ((29:ℕ)*ε) 10 36 0 2 false :=
  Quick.hit (c36_02 s) e10_02 (by decide)

theorem h10_12 : s.Hit ((34:ℕ)*ε) 10 24 1 2 false :=
  Quick.hit (c24_12 s) e10_12 (by decide)

theorem h10_03 : s.Hit ((29:ℕ)*ε) 10 24 0 3 false :=
  Quick.hit (c24_03 s) e10_03 (by decide)

theorem h10_13 : s.Hit ((34:ℕ)*ε) 10 36 1 3 false :=
  Quick.hit (c36_13 s) e10_13 (by decide)

theorem h11_01 : s.Hit ((29:ℕ)*ε) 11 7 0 1 false :=
  Quick.hit (c7_01 s) e11_01 (by decide)

theorem h11_12 : s.Hit ((46:ℕ)*ε) 11 29 1 2 false :=
  Quick.hit (c29_12 s) e11_12 (by decide)

theorem h11_03 : s.Hit ((41:ℕ)*ε) 11 29 0 3 false :=
  Quick.hit (c29_03 s) e11_03 (by decide)

theorem h12_02 : s.Hit ((41:ℕ)*ε) 12 41 0 2 false :=
  Quick.hit (c41_02 s) e12_02 (by decide)

theorem h12_13 : s.Hit ((46:ℕ)*ε) 12 33 1 3 false :=
  Quick.hit (c33_13 s) e12_13 (by decide)

theorem h12_23 : s.Hit ((34:ℕ)*ε) 12 4 2 3 false :=
  Quick.hit (c4_23 s) e12_23 (by decide)

theorem h13_01 : s.Hit ((41:ℕ)*ε) 13 6 0 1 false :=
  Quick.hit (c6_01 s) e13_01 (by decide)

theorem h13_13 : s.Hit ((34:ℕ)*ε) 13 42 1 3 false :=
  Quick.hit (c42_13 s) e13_13 (by decide)

theorem h13_23 : s.Hit ((46:ℕ)*ε) 13 6 2 3 false :=
  Quick.hit (c6_23 s) e13_23 (by decide)

theorem h14_01 : s.Hit ((29:ℕ)*ε) 14 13 0 1 false :=
  Quick.hit (c13_01 s) e14_01 (by decide)

theorem h14_03 : s.Hit ((41:ℕ)*ε) 14 23 0 3 false :=
  Quick.hit (c23_03 s) e14_03 (by decide)

theorem h14_12 : s.Hit ((46:ℕ)*ε) 14 23 1 2 false :=
  Quick.hit (c23_12 s) e14_12 (by decide)

theorem h15_02 : s.Hit ((29:ℕ)*ε) 15 42 0 2 false :=
  Quick.hit (c42_02 s) e15_02 (by decide)

theorem h15_03 : s.Hit ((41:ℕ)*ε) 15 31 0 3 false :=
  Quick.hit (c31_03 s) e15_03 (by decide)

theorem h15_12 : s.Hit ((46:ℕ)*ε) 15 31 1 2 false :=
  Quick.hit (c31_12 s) e15_12 (by decide)

theorem h16_01 : s.Hit ((41:ℕ)*ε) 16 14 0 1 false :=
  Quick.hit (c14_01 s) e16_01 (by decide)

theorem h16_02 : s.Hit ((29:ℕ)*ε) 16 43 0 2 false :=
  Quick.hit (c43_02 s) e16_02 (by decide)

theorem h16_23 : s.Hit ((46:ℕ)*ε) 16 14 2 3 false :=
  Quick.hit (c14_23 s) e16_23 (by decide)

theorem h17_12 : s.Hit ((46:ℕ)*ε) 17 32 1 2 false :=
  Quick.hit (c32_12 s) e17_12 (by decide)

theorem h17_03 : s.Hit ((41:ℕ)*ε) 17 21 0 3 false :=
  Quick.hit (c21_03 s) e17_03 (by decide)

theorem h17_23 : s.Hit ((34:ℕ)*ε) 17 7 2 3 false :=
  Quick.hit (c7_23 s) e17_23 (by decide)

theorem h18_12 : s.Hit ((46:ℕ)*ε) 18 22 1 2 false :=
  Quick.hit (c22_12 s) e18_12 (by decide)

theorem h18_03 : s.Hit ((41:ℕ)*ε) 18 22 0 3 false :=
  Quick.hit (c22_03 s) e18_03 (by decide)

theorem h18_13 : s.Hit ((34:ℕ)*ε) 18 35 1 3 false :=
  Quick.hit (c35_13 s) e18_13 (by decide)

theorem h19_01 : s.Hit ((41:ℕ)*ε) 19 5 0 1 false :=
  Quick.hit (c5_01 s) e19_01 (by decide)

theorem h19_02 : s.Hit ((29:ℕ)*ε) 19 35 0 2 false :=
  Quick.hit (c35_02 s) e19_02 (by decide)

theorem h19_23 : s.Hit ((46:ℕ)*ε) 19 5 2 3 false :=
  Quick.hit (c5_23 s) e19_23 (by decide)

theorem h20_01 : s.Hit ((41:ℕ)*ε) 20 15 0 1 false :=
  Quick.hit (c15_01 s) e20_01 (by decide)

theorem h20_03 : s.Hit ((29:ℕ)*ε) 20 20 0 3 false :=
  Quick.hit (c20_03 s) e20_03 (by decide)

theorem h20_23 : s.Hit ((46:ℕ)*ε) 20 15 2 3 false :=
  Quick.hit (c15_23 s) e20_23 (by decide)

theorem h21_01 : s.Hit ((41:ℕ)*ε) 21 16 0 1 false :=
  Quick.hit (c16_01 s) e21_01 (by decide)

theorem h21_03 : s.Hit ((29:ℕ)*ε) 21 32 0 3 false :=
  Quick.hit (c32_03 s) e21_03 (by decide)

theorem h21_23 : s.Hit ((34:ℕ)*ε) 21 16 2 3 false :=
  Quick.hit (c16_23 s) e21_23 (by decide)

theorem h22_13 : s.Hit ((46:ℕ)*ε) 22 34 1 3 false :=
  Quick.hit (c34_13 s) e22_13 (by decide)

theorem h22_02 : s.Hit ((41:ℕ)*ε) 22 34 0 2 false :=
  Quick.hit (c34_02 s) e22_02 (by decide)

theorem h22_23 : s.Hit ((34:ℕ)*ε) 22 16 2 3 false :=
  Quick.hit (c16_23 s) e22_23 (by decide)

theorem h23_01 : s.Hit ((41:ℕ)*ε) 23 12 0 1 false :=
  Quick.hit (c12_01 s) e23_01 (by decide)

theorem h23_03 : s.Hit ((29:ℕ)*ε) 23 18 0 3 false :=
  Quick.hit (c18_03 s) e23_03 (by decide)

theorem h23_12 : s.Hit ((46:ℕ)*ε) 23 27 1 2 false :=
  Quick.hit (c27_12 s) e23_12 (by decide)

theorem h23_23 : s.Hit ((34:ℕ)*ε) 23 10 2 3 false :=
  Quick.hit (c10_23 s) e23_23 (by decide)

theorem h24_23 : s.Hit ((34:ℕ)*ε) 24 11 2 3 false :=
  Quick.hit (c11_23 s) e24_23 (by decide)

theorem h24_13 : s.Hit ((34:ℕ)*ε) 24 37 1 3 false :=
  Quick.hit (c37_13 s) e24_13 (by decide)

theorem h24_01 : s.Hit ((29:ℕ)*ε) 24 11 0 1 false :=
  Quick.hit (c11_01 s) e24_01 (by decide)

theorem h24_02 : s.Hit ((29:ℕ)*ε) 24 37 0 2 false :=
  Quick.hit (c37_02 s) e24_02 (by decide)

theorem h25_23 : s.Hit ((34:ℕ)*ε) 25 11 2 3 false :=
  Quick.hit (c11_23 s) e25_23 (by decide)

theorem h25_13 : s.Hit ((34:ℕ)*ε) 25 43 1 3 false :=
  Quick.hit (c43_13 s) e25_13 (by decide)

theorem h25_01 : s.Hit ((29:ℕ)*ε) 25 11 0 1 false :=
  Quick.hit (c11_01 s) e25_01 (by decide)

theorem h25_02 : s.Hit ((29:ℕ)*ε) 25 36 0 2 false :=
  Quick.hit (c36_02 s) e25_02 (by decide)

theorem h26_02 : s.Hit ((41:ℕ)*ε) 26 40 0 2 false :=
  Quick.hit (c40_02 s) e26_02 (by decide)

theorem h26_12 : s.Hit ((34:ℕ)*ε) 26 26 1 2 false :=
  Quick.hit (c26_12 s) e26_12 (by decide)

theorem h26_13 : s.Hit ((46:ℕ)*ε) 26 40 1 3 false :=
  Quick.hit (c40_13 s) e26_13 (by decide)

theorem h26_03 : s.Hit ((41:ℕ)*ε) 26 31 0 3 false :=
  Quick.hit (c31_03 s) e26_03 (by decide)

theorem h27_03 : s.Hit ((41:ℕ)*ε) 27 31 0 3 false :=
  Quick.hit (c31_03 s) e27_03 (by decide)

theorem h27_23 : s.Hit ((34:ℕ)*ε) 27 10 2 3 false :=
  Quick.hit (c10_23 s) e27_23 (by decide)

theorem h27_12 : s.Hit ((46:ℕ)*ε) 27 31 1 2 false :=
  Quick.hit (c31_12 s) e27_12 (by decide)

theorem h27_01 : s.Hit ((29:ℕ)*ε) 27 10 0 1 false :=
  Quick.hit (c10_01 s) e27_01 (by decide)

theorem h28_12 : s.Hit ((46:ℕ)*ε) 28 31 1 2 false :=
  Quick.hit (c31_12 s) e28_12 (by decide)

theorem h28_23 : s.Hit ((46:ℕ)*ε) 28 9 2 3 false :=
  Quick.hit (c9_23 s) e28_23 (by decide)

theorem h28_03 : s.Hit ((41:ℕ)*ε) 28 31 0 3 false :=
  Quick.hit (c31_03 s) e28_03 (by decide)

theorem h28_01 : s.Hit ((41:ℕ)*ε) 28 9 0 1 false :=
  Quick.hit (c9_01 s) e28_01 (by decide)

theorem h29_02 : s.Hit ((29:ℕ)*ε) 29 39 0 2 false :=
  Quick.hit (c39_02 s) e29_02 (by decide)

theorem h29_12 : s.Hit ((34:ℕ)*ε) 29 24 1 2 false :=
  Quick.hit (c24_12 s) e29_12 (by decide)

theorem h29_13 : s.Hit ((46:ℕ)*ε) 29 39 1 3 false :=
  Quick.hit (c39_13 s) e29_13 (by decide)

theorem h29_03 : s.Hit ((29:ℕ)*ε) 29 18 0 3 false :=
  Quick.hit (c18_03 s) e29_03 (by decide)

theorem h30_23 : s.Hit ((46:ℕ)*ε) 30 9 2 3 false :=
  Quick.hit (c9_23 s) e30_23 (by decide)

theorem h30_12 : s.Hit ((34:ℕ)*ε) 30 24 1 2 false :=
  Quick.hit (c24_12 s) e30_12 (by decide)

theorem h30_01 : s.Hit ((41:ℕ)*ε) 30 9 0 1 false :=
  Quick.hit (c9_01 s) e30_01 (by decide)

theorem h30_03 : s.Hit ((41:ℕ)*ε) 30 29 0 3 false :=
  Quick.hit (c29_03 s) e30_03 (by decide)

theorem h31_23 : s.Hit ((34:ℕ)*ε) 31 13 2 3 false :=
  Quick.hit (c13_23 s) e31_23 (by decide)

theorem h31_02 : s.Hit ((29:ℕ)*ε) 31 38 0 2 false :=
  Quick.hit (c38_02 s) e31_02 (by decide)

theorem h31_01 : s.Hit ((41:ℕ)*ε) 31 9 0 1 false :=
  Quick.hit (c9_01 s) e31_01 (by decide)

theorem h31_13 : s.Hit ((46:ℕ)*ε) 31 33 1 3 false :=
  Quick.hit (c33_13 s) e31_13 (by decide)

theorem h32_12 : s.Hit ((34:ℕ)*ε) 32 28 1 2 false :=
  Quick.hit (c28_12 s) e32_12 (by decide)

theorem h32_01 : s.Hit ((29:ℕ)*ε) 32 8 0 1 false :=
  Quick.hit (c8_01 s) e32_01 (by decide)

theorem h32_03 : s.Hit ((29:ℕ)*ε) 32 28 0 3 false :=
  Quick.hit (c28_03 s) e32_03 (by decide)

theorem h32_23 : s.Hit ((46:ℕ)*ε) 32 6 2 3 false :=
  Quick.hit (c6_23 s) e32_23 (by decide)

theorem h33_03 : s.Hit ((41:ℕ)*ε) 33 27 0 3 false :=
  Quick.hit (c27_03 s) e33_03 (by decide)

theorem h33_13 : s.Hit ((34:ℕ)*ε) 33 37 1 3 false :=
  Quick.hit (c37_13 s) e33_13 (by decide)

theorem h33_12 : s.Hit ((46:ℕ)*ε) 33 27 1 2 false :=
  Quick.hit (c27_12 s) e33_12 (by decide)

theorem h33_02 : s.Hit ((41:ℕ)*ε) 33 44 0 2 false :=
  Quick.hit (c44_02 s) e33_02 (by decide)

theorem h34_02 : s.Hit ((41:ℕ)*ε) 34 44 0 2 false :=
  Quick.hit (c44_02 s) e34_02 (by decide)

theorem h34_23 : s.Hit ((46:ℕ)*ε) 34 15 2 3 false :=
  Quick.hit (c15_23 s) e34_23 (by decide)

theorem h34_03 : s.Hit ((29:ℕ)*ε) 34 32 0 3 false :=
  Quick.hit (c32_03 s) e34_03 (by decide)

theorem h34_01 : s.Hit ((41:ℕ)*ε) 34 15 0 1 false :=
  Quick.hit (c15_01 s) e34_01 (by decide)

theorem h35_02 : s.Hit ((41:ℕ)*ε) 35 34 0 2 false :=
  Quick.hit (c34_02 s) e35_02 (by decide)

theorem h35_01 : s.Hit ((41:ℕ)*ε) 35 16 0 1 false :=
  Quick.hit (c16_01 s) e35_01 (by decide)

theorem h35_13 : s.Hit ((46:ℕ)*ε) 35 34 1 3 false :=
  Quick.hit (c34_13 s) e35_13 (by decide)

theorem h35_23 : s.Hit ((34:ℕ)*ε) 35 10 2 3 false :=
  Quick.hit (c10_23 s) e35_23 (by decide)

theorem h36_12 : s.Hit ((34:ℕ)*ε) 36 28 1 2 false :=
  Quick.hit (c28_12 s) e36_12 (by decide)

theorem h36_23 : s.Hit ((46:ℕ)*ε) 36 9 2 3 false :=
  Quick.hit (c9_23 s) e36_23 (by decide)

theorem h36_13 : s.Hit ((46:ℕ)*ε) 36 39 1 3 false :=
  Quick.hit (c39_13 s) e36_13 (by decide)

theorem h36_03 : s.Hit ((29:ℕ)*ε) 36 28 0 3 false :=
  Quick.hit (c28_03 s) e36_03 (by decide)

theorem h36_01 : s.Hit ((41:ℕ)*ε) 36 9 0 1 false :=
  Quick.hit (c9_01 s) e36_01 (by decide)

theorem h37_01 : s.Hit ((41:ℕ)*ε) 37 9 0 1 false :=
  Quick.hit (c9_01 s) e37_01 (by decide)

theorem h37_03 : s.Hit ((41:ℕ)*ε) 37 27 0 3 false :=
  Quick.hit (c27_03 s) e37_03 (by decide)

theorem h37_23 : s.Hit ((46:ℕ)*ε) 37 9 2 3 false :=
  Quick.hit (c9_23 s) e37_23 (by decide)

theorem h37_12 : s.Hit ((46:ℕ)*ε) 37 27 1 2 false :=
  Quick.hit (c27_12 s) e37_12 (by decide)

theorem h38_23 : s.Hit ((46:ℕ)*ε) 38 9 2 3 false :=
  Quick.hit (c9_23 s) e38_23 (by decide)

theorem h38_03 : s.Hit ((29:ℕ)*ε) 38 25 0 3 false :=
  Quick.hit (c25_03 s) e38_03 (by decide)

theorem h38_01 : s.Hit ((41:ℕ)*ε) 38 9 0 1 false :=
  Quick.hit (c9_01 s) e38_01 (by decide)

theorem h38_12 : s.Hit ((34:ℕ)*ε) 38 25 1 2 false :=
  Quick.hit (c25_12 s) e38_12 (by decide)

theorem h39_02 : s.Hit ((29:ℕ)*ε) 39 36 0 2 false :=
  Quick.hit (c36_02 s) e39_02 (by decide)

theorem h39_01 : s.Hit ((41:ℕ)*ε) 39 12 0 1 false :=
  Quick.hit (c12_01 s) e39_01 (by decide)

theorem h39_13 : s.Hit ((34:ℕ)*ε) 39 36 1 3 false :=
  Quick.hit (c36_13 s) e39_13 (by decide)

theorem h39_23 : s.Hit ((46:ℕ)*ε) 39 12 2 3 false :=
  Quick.hit (c12_23 s) e39_23 (by decide)

theorem h40_02 : s.Hit ((29:ℕ)*ε) 40 37 0 2 false :=
  Quick.hit (c37_02 s) e40_02 (by decide)

theorem h40_01 : s.Hit ((29:ℕ)*ε) 40 10 0 1 false :=
  Quick.hit (c10_01 s) e40_01 (by decide)

theorem h40_12 : s.Hit ((54:ℕ)*ε) 40 20 1 2 false :=
  Quick.hit (c20_12 s) e40_12 (by decide)

theorem h40_03 : s.Hit ((41:ℕ)*ε) 40 27 0 3 false :=
  Quick.hit (c27_03 s) e40_03 (by decide)

theorem h41_03 : s.Hit ((41:ℕ)*ε) 41 27 0 3 false :=
  Quick.hit (c27_03 s) e41_03 (by decide)

theorem h41_13 : s.Hit ((34:ℕ)*ε) 41 43 1 3 false :=
  Quick.hit (c43_13 s) e41_13 (by decide)

theorem h41_12 : s.Hit ((54:ℕ)*ε) 41 20 1 2 false :=
  Quick.hit (c20_12 s) e41_12 (by decide)

theorem h41_02 : s.Hit ((29:ℕ)*ε) 41 43 0 2 false :=
  Quick.hit (c43_02 s) e41_02 (by decide)

theorem h42_01 : s.Hit ((41:ℕ)*ε) 42 14 0 1 false :=
  Quick.hit (c14_01 s) e42_01 (by decide)

theorem h42_12 : s.Hit ((46:ℕ)*ε) 42 27 1 2 false :=
  Quick.hit (c27_12 s) e42_12 (by decide)

theorem h42_23 : s.Hit ((46:ℕ)*ε) 42 14 2 3 false :=
  Quick.hit (c14_23 s) e42_23 (by decide)

theorem h42_03 : s.Hit ((41:ℕ)*ε) 42 27 0 3 false :=
  Quick.hit (c27_03 s) e42_03 (by decide)

theorem h43_23 : s.Hit ((46:ℕ)*ε) 43 14 2 3 false :=
  Quick.hit (c14_23 s) e43_23 (by decide)

theorem h43_12 : s.Hit ((34:ℕ)*ε) 43 25 1 2 false :=
  Quick.hit (c25_12 s) e43_12 (by decide)

theorem h43_01 : s.Hit ((41:ℕ)*ε) 43 14 0 1 false :=
  Quick.hit (c14_01 s) e43_01 (by decide)

theorem h43_03 : s.Hit ((29:ℕ)*ε) 43 25 0 3 false :=
  Quick.hit (c25_03 s) e43_03 (by decide)

theorem h44_23 : s.Hit ((34:ℕ)*ε) 44 4 2 3 false :=
  Quick.hit (c4_23 s) e44_23 (by decide)

theorem h44_02 : s.Hit ((29:ℕ)*ε) 44 38 0 2 false :=
  Quick.hit (c38_02 s) e44_02 (by decide)

theorem h44_03 : s.Hit ((41:ℕ)*ε) 44 30 0 3 false :=
  Quick.hit (c30_03 s) e44_03 (by decide)

theorem h44_12 : s.Hit ((46:ℕ)*ε) 44 30 1 2 false :=
  Quick.hit (c30_12 s) e44_12 (by decide)

theorem h44_01 : s.Hit ((41:ℕ)*ε) 44 4 0 1 false :=
  Quick.hit (c4_01 s) e44_01 (by decide)

theorem h45_23 : s.Hit ((34:ℕ)*ε) 45 8 2 3 false :=
  Quick.hit (c8_23 s) e45_23 (by decide)

theorem h45_03 : s.Hit ((52:ℕ)*ε) 45 19 0 3 false :=
  Quick.hit (c19_03 s) e45_03 (by decide)

theorem h45_01 : s.Hit ((41:ℕ)*ε) 45 4 0 1 false :=
  Quick.hit (c4_01 s) e45_01 (by decide)

theorem h45_12 : s.Hit ((46:ℕ)*ε) 45 23 1 2 false :=
  Quick.hit (c23_12 s) e45_12 (by decide)

theorem h46_23 : s.Hit ((46:ℕ)*ε) 46 6 2 3 false :=
  Quick.hit (c6_23 s) e46_23 (by decide)

theorem h46_03 : s.Hit ((52:ℕ)*ε) 46 19 0 3 false :=
  Quick.hit (c19_03 s) e46_03 (by decide)

theorem h46_02 : s.Hit ((52:ℕ)*ε) 46 33 0 2 false :=
  Quick.hit (c33_02 s) e46_02 (by decide)

theorem h46_12 : s.Hit ((57:ℕ)*ε) 46 19 1 2 false :=
  Quick.hit (c19_12 s) e46_12 (by decide)

theorem h46_13 : s.Hit ((46:ℕ)*ε) 46 33 1 3 false :=
  Quick.hit (c33_13 s) e46_13 (by decide)

theorem h47_13 : s.Hit ((46:ℕ)*ε) 47 33 1 3 false :=
  Quick.hit (c33_13 s) e47_13 (by decide)

theorem h47_01 : s.Hit ((41:ℕ)*ε) 47 6 0 1 false :=
  Quick.hit (c6_01 s) e47_01 (by decide)

theorem h47_02 : s.Hit ((52:ℕ)*ε) 47 33 0 2 false :=
  Quick.hit (c33_02 s) e47_02 (by decide)

theorem h47_23 : s.Hit ((67:ℕ)*ε) 47 17 2 3 false :=
  Quick.hit (c17_23 s) e47_23 (by decide)

theorem h48_03 : s.Hit ((41:ℕ)*ε) 48 23 0 3 false :=
  Quick.hit (c23_03 s) e48_03 (by decide)

theorem h48_13 : s.Hit ((57:ℕ)*ε) 48 41 1 3 false :=
  Quick.hit (c41_13 s) e48_13 (by decide)

theorem h48_01 : s.Hit ((74:ℕ)*ε) 48 17 0 1 false :=
  Quick.hit (c17_01 s) e48_01 (by decide)

theorem h48_23 : s.Hit ((67:ℕ)*ε) 48 17 2 3 false :=
  Quick.hit (c17_23 s) e48_23 (by decide)

theorem h49_23 : s.Hit ((67:ℕ)*ε) 49 17 2 3 false :=
  Quick.hit (c17_23 s) e49_23 (by decide)

theorem h49_12 : s.Hit ((46:ℕ)*ε) 49 23 1 2 false :=
  Quick.hit (c23_12 s) e49_12 (by decide)

theorem h49_01 : s.Hit ((74:ℕ)*ε) 49 17 0 1 false :=
  Quick.hit (c17_01 s) e49_01 (by decide)

theorem h49_03 : s.Hit ((52:ℕ)*ε) 49 19 0 3 false :=
  Quick.hit (c19_03 s) e49_03 (by decide)

theorem h50_02 : s.Hit ((29:ℕ)*ε) 50 38 0 2 false :=
  Quick.hit (c38_02 s) e50_02 (by decide)

theorem h50_03 : s.Hit ((41:ℕ)*ε) 50 23 0 3 false :=
  Quick.hit (c23_03 s) e50_03 (by decide)

theorem h50_13 : s.Hit ((34:ℕ)*ε) 50 38 1 3 false :=
  Quick.hit (c38_13 s) e50_13 (by decide)

theorem h50_12 : s.Hit ((46:ℕ)*ε) 50 23 1 2 false :=
  Quick.hit (c23_12 s) e50_12 (by decide)

theorem h51_02 : s.Hit ((41:ℕ)*ε) 51 41 0 2 false :=
  Quick.hit (c41_02 s) e51_02 (by decide)

theorem h51_12 : s.Hit ((46:ℕ)*ε) 51 23 1 2 false :=
  Quick.hit (c23_12 s) e51_12 (by decide)

theorem h51_13 : s.Hit ((46:ℕ)*ε) 51 33 1 3 false :=
  Quick.hit (c33_13 s) e51_13 (by decide)

theorem h51_03 : s.Hit ((41:ℕ)*ε) 51 23 0 3 false :=
  Quick.hit (c23_03 s) e51_03 (by decide)

theorem h52_01 : s.Hit ((29:ℕ)*ε) 52 8 0 1 false :=
  Quick.hit (c8_01 s) e52_01 (by decide)

theorem h52_03 : s.Hit ((41:ℕ)*ε) 52 27 0 3 false :=
  Quick.hit (c27_03 s) e52_03 (by decide)

theorem h52_23 : s.Hit ((34:ℕ)*ε) 52 8 2 3 false :=
  Quick.hit (c8_23 s) e52_23 (by decide)

theorem h52_12 : s.Hit ((46:ℕ)*ε) 52 27 1 2 false :=
  Quick.hit (c27_12 s) e52_12 (by decide)

theorem h53_23 : s.Hit ((34:ℕ)*ε) 53 8 2 3 false :=
  Quick.hit (c8_23 s) e53_23 (by decide)

theorem h53_03 : s.Hit ((29:ℕ)*ε) 53 25 0 3 false :=
  Quick.hit (c25_03 s) e53_03 (by decide)

theorem h53_01 : s.Hit ((29:ℕ)*ε) 53 8 0 1 false :=
  Quick.hit (c8_01 s) e53_01 (by decide)

theorem h53_12 : s.Hit ((34:ℕ)*ε) 53 25 1 2 false :=
  Quick.hit (c25_12 s) e53_12 (by decide)

theorem h54_23 : s.Hit ((34:ℕ)*ε) 54 8 2 3 false :=
  Quick.hit (c8_23 s) e54_23 (by decide)

theorem h54_03 : s.Hit ((29:ℕ)*ε) 54 24 0 3 false :=
  Quick.hit (c24_03 s) e54_03 (by decide)

theorem h54_01 : s.Hit ((29:ℕ)*ε) 54 8 0 1 false :=
  Quick.hit (c8_01 s) e54_01 (by decide)

theorem h54_12 : s.Hit ((34:ℕ)*ε) 54 24 1 2 false :=
  Quick.hit (c24_12 s) e54_12 (by decide)

theorem h55_13 : s.Hit ((34:ℕ)*ε) 55 38 1 3 false :=
  Quick.hit (c38_13 s) e55_13 (by decide)

theorem h55_03 : s.Hit ((41:ℕ)*ε) 55 29 0 3 false :=
  Quick.hit (c29_03 s) e55_03 (by decide)

theorem h55_02 : s.Hit ((29:ℕ)*ε) 55 38 0 2 false :=
  Quick.hit (c38_02 s) e55_02 (by decide)

theorem h55_12 : s.Hit ((46:ℕ)*ε) 55 29 1 2 false :=
  Quick.hit (c29_12 s) e55_12 (by decide)

theorem h56_02 : s.Hit ((29:ℕ)*ε) 56 38 0 2 false :=
  Quick.hit (c38_02 s) e56_02 (by decide)

theorem h56_03 : s.Hit ((29:ℕ)*ε) 56 18 0 3 false :=
  Quick.hit (c18_03 s) e56_03 (by decide)

theorem h56_13 : s.Hit ((34:ℕ)*ε) 56 38 1 3 false :=
  Quick.hit (c38_13 s) e56_13 (by decide)

theorem h56_12 : s.Hit ((88:ℕ)*ε) 56 21 1 2 false :=
  Quick.hit (c21_12 s) e56_12 (by decide)

theorem h57_02 : s.Hit ((41:ℕ)*ε) 57 40 0 2 false :=
  Quick.hit (c40_02 s) e57_02 (by decide)

theorem h57_01 : s.Hit ((41:ℕ)*ε) 57 14 0 1 false :=
  Quick.hit (c14_01 s) e57_01 (by decide)

theorem h57_13 : s.Hit ((46:ℕ)*ε) 57 40 1 3 false :=
  Quick.hit (c40_13 s) e57_13 (by decide)

theorem h57_23 : s.Hit ((79:ℕ)*ε) 57 3 2 3 false :=
  Quick.hit (c3_23 s) e57_23 (by decide)

theorem h58_23 : s.Hit ((46:ℕ)*ε) 58 12 2 3 false :=
  Quick.hit (c12_23 s) e58_23 (by decide)

theorem h58_13 : s.Hit ((34:ℕ)*ε) 58 43 1 3 false :=
  Quick.hit (c43_13 s) e58_13 (by decide)

theorem h58_12 : s.Hit ((62:ℕ)*ε) 58 18 1 2 false :=
  Quick.hit (c18_12 s) e58_12 (by decide)

theorem h58_03 : s.Hit ((29:ℕ)*ε) 58 18 0 3 false :=
  Quick.hit (c18_03 s) e58_03 (by decide)

theorem h59_03 : s.Hit ((29:ℕ)*ε) 59 25 0 3 false :=
  Quick.hit (c25_03 s) e59_03 (by decide)

theorem h59_01 : s.Hit ((41:ℕ)*ε) 59 12 0 1 false :=
  Quick.hit (c12_01 s) e59_01 (by decide)

theorem h59_12 : s.Hit ((62:ℕ)*ε) 59 18 1 2 false :=
  Quick.hit (c18_12 s) e59_12 (by decide)

theorem h59_23 : s.Hit ((34:ℕ)*ε) 59 7 2 3 false :=
  Quick.hit (c7_23 s) e59_23 (by decide)

theorem h60_12 : s.Hit ((46:ℕ)*ε) 60 32 1 2 false :=
  Quick.hit (c32_12 s) e60_12 (by decide)

theorem h60_23 : s.Hit ((79:ℕ)*ε) 60 3 2 3 false :=
  Quick.hit (c3_23 s) e60_23 (by decide)

theorem h60_13 : s.Hit ((57:ℕ)*ε) 60 44 1 3 false :=
  Quick.hit (c44_13 s) e60_13 (by decide)

theorem h60_01 : s.Hit ((62:ℕ)*ε) 60 3 0 1 false :=
  Quick.hit (c3_01 s) e60_01 (by decide)

theorem h61_23 : s.Hit ((79:ℕ)*ε) 61 3 2 3 false :=
  Quick.hit (c3_23 s) e61_23 (by decide)

theorem h61_03 : s.Hit ((41:ℕ)*ε) 61 21 0 3 false :=
  Quick.hit (c21_03 s) e61_03 (by decide)

theorem h61_01 : s.Hit ((62:ℕ)*ε) 61 3 0 1 false :=
  Quick.hit (c3_01 s) e61_01 (by decide)

theorem h61_12 : s.Hit ((88:ℕ)*ε) 61 21 1 2 false :=
  Quick.hit (c21_12 s) e61_12 (by decide)

theorem h62_02 : s.Hit ((29:ℕ)*ε) 62 38 0 2 false :=
  Quick.hit (c38_02 s) e62_02 (by decide)

theorem h62_03 : s.Hit ((41:ℕ)*ε) 62 31 0 3 false :=
  Quick.hit (c31_03 s) e62_03 (by decide)

theorem h62_13 : s.Hit ((34:ℕ)*ε) 62 38 1 3 false :=
  Quick.hit (c38_13 s) e62_13 (by decide)

theorem h62_12 : s.Hit ((46:ℕ)*ε) 62 22 1 2 false :=
  Quick.hit (c22_12 s) e62_12 (by decide)

theorem h63_23 : s.Hit ((46:ℕ)*ε) 63 12 2 3 false :=
  Quick.hit (c12_23 s) e63_23 (by decide)

theorem h63_13 : s.Hit ((34:ℕ)*ε) 63 35 1 3 false :=
  Quick.hit (c35_13 s) e63_13 (by decide)

theorem h63_01 : s.Hit ((41:ℕ)*ε) 63 12 0 1 false :=
  Quick.hit (c12_01 s) e63_01 (by decide)

theorem h63_02 : s.Hit ((29:ℕ)*ε) 63 35 0 2 false :=
  Quick.hit (c35_02 s) e63_02 (by decide)

theorem h64_23 : s.Hit ((46:ℕ)*ε) 64 5 2 3 false :=
  Quick.hit (c5_23 s) e64_23 (by decide)

theorem h64_03 : s.Hit ((41:ℕ)*ε) 64 22 0 3 false :=
  Quick.hit (c22_03 s) e64_03 (by decide)

theorem h64_01 : s.Hit ((41:ℕ)*ε) 64 5 0 1 false :=
  Quick.hit (c5_01 s) e64_01 (by decide)

theorem h64_12 : s.Hit ((46:ℕ)*ε) 64 22 1 2 true :=
  Quick.hit (c22_12 s) e64_12 (by decide)

end
end MIPStar.Connes.Phase3Gap.FastFold
