import Deprecated.Connes.FocusFold65Paths

/-! FOCUS §4. Hits of Fold65 with the stronger error estimate.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Fold65.Fine
open Square Win Crown
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem h3_01 : s.Hit ((164:ℕ)*ε) 3 10 0 1 false :=
  (c10_01 s).hit e3_01 (by decide)

theorem h3_13 : s.Hit ((164:ℕ)*ε) 3 37 1 3 false :=
  (c37_13 s).hit e3_13 (by decide)

theorem h3_23 : s.Hit ((164:ℕ)*ε) 3 10 2 3 false :=
  (c10_23 s).hit e3_23 (by decide)

theorem h4_02 : s.Hit ((164:ℕ)*ε) 4 39 0 2 false :=
  (c39_02 s).hit e4_02 (by decide)

theorem h4_03 : s.Hit ((164:ℕ)*ε) 4 28 0 3 false :=
  (c28_03 s).hit e4_03 (by decide)

theorem h4_12 : s.Hit ((164:ℕ)*ε) 4 28 1 2 false :=
  (c28_12 s).hit e4_12 (by decide)

theorem h5_02 : s.Hit ((164:ℕ)*ε) 5 39 0 2 false :=
  (c39_02 s).hit e5_02 (by decide)

theorem h5_13 : s.Hit ((224:ℕ)*ε) 5 39 1 3 false :=
  (c39_13 s).hit e5_13 (by decide)

theorem h5_23 : s.Hit ((164:ℕ)*ε) 5 13 2 3 false :=
  (c13_23 s).hit e5_23 (by decide)

theorem h6_01 : s.Hit ((164:ℕ)*ε) 6 8 0 1 false :=
  (c8_01 s).hit e6_01 (by decide)

theorem h6_13 : s.Hit ((164:ℕ)*ε) 6 38 1 3 false :=
  (c38_13 s).hit e6_13 (by decide)

theorem h6_02 : s.Hit ((164:ℕ)*ε) 6 38 0 2 false :=
  (c38_02 s).hit e6_02 (by decide)

theorem h6_23 : s.Hit ((164:ℕ)*ε) 6 8 2 3 false :=
  (c8_23 s).hit e6_23 (by decide)

theorem h7_02 : s.Hit ((224:ℕ)*ε) 7 40 0 2 false :=
  (c40_02 s).hit e7_02 (by decide)

theorem h7_03 : s.Hit ((164:ℕ)*ε) 7 26 0 3 false :=
  (c26_03 s).hit e7_03 (by decide)

theorem h7_13 : s.Hit ((224:ℕ)*ε) 7 40 1 3 false :=
  (c40_13 s).hit e7_13 (by decide)

theorem h8_01 : s.Hit ((164:ℕ)*ε) 8 11 0 1 false :=
  (c11_01 s).hit e8_01 (by decide)

theorem h8_03 : s.Hit ((164:ℕ)*ε) 8 26 0 3 false :=
  (c26_03 s).hit e8_03 (by decide)

theorem h8_12 : s.Hit ((164:ℕ)*ε) 8 26 1 2 false :=
  (c26_12 s).hit e8_12 (by decide)

theorem h8_23 : s.Hit ((164:ℕ)*ε) 8 11 2 3 false :=
  (c11_23 s).hit e8_23 (by decide)

theorem h9_02 : s.Hit ((164:ℕ)*ε) 9 37 0 2 false :=
  (c37_02 s).hit e9_02 (by decide)

theorem h9_12 : s.Hit ((164:ℕ)*ε) 9 25 1 2 false :=
  (c25_12 s).hit e9_12 (by decide)

theorem h9_03 : s.Hit ((164:ℕ)*ε) 9 25 0 3 false :=
  (c25_03 s).hit e9_03 (by decide)

theorem h9_13 : s.Hit ((164:ℕ)*ε) 9 43 1 3 false :=
  (c43_13 s).hit e9_13 (by decide)

theorem h10_02 : s.Hit ((164:ℕ)*ε) 10 36 0 2 false :=
  (c36_02 s).hit e10_02 (by decide)

theorem h10_12 : s.Hit ((164:ℕ)*ε) 10 24 1 2 false :=
  (c24_12 s).hit e10_12 (by decide)

theorem h10_03 : s.Hit ((164:ℕ)*ε) 10 24 0 3 false :=
  (c24_03 s).hit e10_03 (by decide)

theorem h10_13 : s.Hit ((164:ℕ)*ε) 10 36 1 3 false :=
  (c36_13 s).hit e10_13 (by decide)

theorem h11_01 : s.Hit ((164:ℕ)*ε) 11 7 0 1 false :=
  (c7_01 s).hit e11_01 (by decide)

theorem h11_12 : s.Hit ((224:ℕ)*ε) 11 29 1 2 false :=
  (c29_12 s).hit e11_12 (by decide)

theorem h11_03 : s.Hit ((224:ℕ)*ε) 11 29 0 3 false :=
  (c29_03 s).hit e11_03 (by decide)

theorem h12_02 : s.Hit ((224:ℕ)*ε) 12 41 0 2 false :=
  (c41_02 s).hit e12_02 (by decide)

theorem h12_13 : s.Hit ((224:ℕ)*ε) 12 33 1 3 false :=
  (c33_13 s).hit e12_13 (by decide)

theorem h12_23 : s.Hit ((164:ℕ)*ε) 12 4 2 3 false :=
  (c4_23 s).hit e12_23 (by decide)

theorem h13_01 : s.Hit ((224:ℕ)*ε) 13 6 0 1 false :=
  (c6_01 s).hit e13_01 (by decide)

theorem h13_13 : s.Hit ((164:ℕ)*ε) 13 42 1 3 false :=
  (c42_13 s).hit e13_13 (by decide)

theorem h13_23 : s.Hit ((224:ℕ)*ε) 13 6 2 3 false :=
  (c6_23 s).hit e13_23 (by decide)

theorem h14_01 : s.Hit ((164:ℕ)*ε) 14 13 0 1 false :=
  (c13_01 s).hit e14_01 (by decide)

theorem h14_03 : s.Hit ((224:ℕ)*ε) 14 23 0 3 false :=
  (c23_03 s).hit e14_03 (by decide)

theorem h14_12 : s.Hit ((224:ℕ)*ε) 14 23 1 2 false :=
  (c23_12 s).hit e14_12 (by decide)

theorem h15_02 : s.Hit ((164:ℕ)*ε) 15 42 0 2 false :=
  (c42_02 s).hit e15_02 (by decide)

theorem h15_03 : s.Hit ((224:ℕ)*ε) 15 31 0 3 false :=
  (c31_03 s).hit e15_03 (by decide)

theorem h15_12 : s.Hit ((224:ℕ)*ε) 15 31 1 2 false :=
  (c31_12 s).hit e15_12 (by decide)

theorem h16_01 : s.Hit ((224:ℕ)*ε) 16 14 0 1 false :=
  (c14_01 s).hit e16_01 (by decide)

theorem h16_02 : s.Hit ((164:ℕ)*ε) 16 43 0 2 false :=
  (c43_02 s).hit e16_02 (by decide)

theorem h16_23 : s.Hit ((224:ℕ)*ε) 16 14 2 3 false :=
  (c14_23 s).hit e16_23 (by decide)

theorem h17_12 : s.Hit ((224:ℕ)*ε) 17 32 1 2 false :=
  (c32_12 s).hit e17_12 (by decide)

theorem h17_03 : s.Hit ((224:ℕ)*ε) 17 21 0 3 false :=
  (c21_03 s).hit e17_03 (by decide)

theorem h17_23 : s.Hit ((164:ℕ)*ε) 17 7 2 3 false :=
  (c7_23 s).hit e17_23 (by decide)

theorem h18_12 : s.Hit ((224:ℕ)*ε) 18 22 1 2 false :=
  (c22_12 s).hit e18_12 (by decide)

theorem h18_03 : s.Hit ((224:ℕ)*ε) 18 22 0 3 false :=
  (c22_03 s).hit e18_03 (by decide)

theorem h18_13 : s.Hit ((164:ℕ)*ε) 18 35 1 3 false :=
  (c35_13 s).hit e18_13 (by decide)

theorem h19_01 : s.Hit ((224:ℕ)*ε) 19 5 0 1 false :=
  (c5_01 s).hit e19_01 (by decide)

theorem h19_02 : s.Hit ((164:ℕ)*ε) 19 35 0 2 false :=
  (c35_02 s).hit e19_02 (by decide)

theorem h19_23 : s.Hit ((224:ℕ)*ε) 19 5 2 3 false :=
  (c5_23 s).hit e19_23 (by decide)

theorem h20_01 : s.Hit ((224:ℕ)*ε) 20 15 0 1 false :=
  (c15_01 s).hit e20_01 (by decide)

theorem h20_03 : s.Hit ((164:ℕ)*ε) 20 20 0 3 false :=
  (c20_03 s).hit e20_03 (by decide)

theorem h20_23 : s.Hit ((224:ℕ)*ε) 20 15 2 3 false :=
  (c15_23 s).hit e20_23 (by decide)

theorem h21_01 : s.Hit ((224:ℕ)*ε) 21 16 0 1 false :=
  (c16_01 s).hit e21_01 (by decide)

theorem h21_03 : s.Hit ((164:ℕ)*ε) 21 32 0 3 false :=
  (c32_03 s).hit e21_03 (by decide)

theorem h21_23 : s.Hit ((164:ℕ)*ε) 21 16 2 3 false :=
  (c16_23 s).hit e21_23 (by decide)

theorem h22_13 : s.Hit ((224:ℕ)*ε) 22 34 1 3 false :=
  (c34_13 s).hit e22_13 (by decide)

theorem h22_02 : s.Hit ((224:ℕ)*ε) 22 34 0 2 false :=
  (c34_02 s).hit e22_02 (by decide)

theorem h22_23 : s.Hit ((164:ℕ)*ε) 22 16 2 3 false :=
  (c16_23 s).hit e22_23 (by decide)

theorem h23_01 : s.Hit ((224:ℕ)*ε) 23 12 0 1 false :=
  (c12_01 s).hit e23_01 (by decide)

theorem h23_03 : s.Hit ((164:ℕ)*ε) 23 18 0 3 false :=
  (c18_03 s).hit e23_03 (by decide)

theorem h23_12 : s.Hit ((224:ℕ)*ε) 23 27 1 2 false :=
  (c27_12 s).hit e23_12 (by decide)

theorem h23_23 : s.Hit ((164:ℕ)*ε) 23 10 2 3 false :=
  (c10_23 s).hit e23_23 (by decide)

theorem h24_23 : s.Hit ((164:ℕ)*ε) 24 11 2 3 false :=
  (c11_23 s).hit e24_23 (by decide)

theorem h24_13 : s.Hit ((164:ℕ)*ε) 24 37 1 3 false :=
  (c37_13 s).hit e24_13 (by decide)

theorem h24_01 : s.Hit ((164:ℕ)*ε) 24 11 0 1 false :=
  (c11_01 s).hit e24_01 (by decide)

theorem h24_02 : s.Hit ((164:ℕ)*ε) 24 37 0 2 false :=
  (c37_02 s).hit e24_02 (by decide)

theorem h25_23 : s.Hit ((164:ℕ)*ε) 25 11 2 3 false :=
  (c11_23 s).hit e25_23 (by decide)

theorem h25_13 : s.Hit ((164:ℕ)*ε) 25 43 1 3 false :=
  (c43_13 s).hit e25_13 (by decide)

theorem h25_01 : s.Hit ((164:ℕ)*ε) 25 11 0 1 false :=
  (c11_01 s).hit e25_01 (by decide)

theorem h25_02 : s.Hit ((164:ℕ)*ε) 25 36 0 2 false :=
  (c36_02 s).hit e25_02 (by decide)

theorem h26_02 : s.Hit ((224:ℕ)*ε) 26 40 0 2 false :=
  (c40_02 s).hit e26_02 (by decide)

theorem h26_12 : s.Hit ((164:ℕ)*ε) 26 26 1 2 false :=
  (c26_12 s).hit e26_12 (by decide)

theorem h26_13 : s.Hit ((224:ℕ)*ε) 26 40 1 3 false :=
  (c40_13 s).hit e26_13 (by decide)

theorem h26_03 : s.Hit ((224:ℕ)*ε) 26 31 0 3 false :=
  (c31_03 s).hit e26_03 (by decide)

theorem h27_03 : s.Hit ((224:ℕ)*ε) 27 31 0 3 false :=
  (c31_03 s).hit e27_03 (by decide)

theorem h27_23 : s.Hit ((164:ℕ)*ε) 27 10 2 3 false :=
  (c10_23 s).hit e27_23 (by decide)

theorem h27_12 : s.Hit ((224:ℕ)*ε) 27 31 1 2 false :=
  (c31_12 s).hit e27_12 (by decide)

theorem h27_01 : s.Hit ((164:ℕ)*ε) 27 10 0 1 false :=
  (c10_01 s).hit e27_01 (by decide)

theorem h28_12 : s.Hit ((224:ℕ)*ε) 28 31 1 2 false :=
  (c31_12 s).hit e28_12 (by decide)

theorem h28_23 : s.Hit ((224:ℕ)*ε) 28 9 2 3 false :=
  (c9_23 s).hit e28_23 (by decide)

theorem h28_03 : s.Hit ((224:ℕ)*ε) 28 31 0 3 false :=
  (c31_03 s).hit e28_03 (by decide)

theorem h28_01 : s.Hit ((224:ℕ)*ε) 28 9 0 1 false :=
  (c9_01 s).hit e28_01 (by decide)

theorem h29_02 : s.Hit ((164:ℕ)*ε) 29 39 0 2 false :=
  (c39_02 s).hit e29_02 (by decide)

theorem h29_12 : s.Hit ((164:ℕ)*ε) 29 24 1 2 false :=
  (c24_12 s).hit e29_12 (by decide)

theorem h29_13 : s.Hit ((224:ℕ)*ε) 29 39 1 3 false :=
  (c39_13 s).hit e29_13 (by decide)

theorem h29_03 : s.Hit ((164:ℕ)*ε) 29 18 0 3 false :=
  (c18_03 s).hit e29_03 (by decide)

theorem h30_23 : s.Hit ((224:ℕ)*ε) 30 9 2 3 false :=
  (c9_23 s).hit e30_23 (by decide)

theorem h30_12 : s.Hit ((164:ℕ)*ε) 30 24 1 2 false :=
  (c24_12 s).hit e30_12 (by decide)

theorem h30_01 : s.Hit ((224:ℕ)*ε) 30 9 0 1 false :=
  (c9_01 s).hit e30_01 (by decide)

theorem h30_03 : s.Hit ((224:ℕ)*ε) 30 29 0 3 false :=
  (c29_03 s).hit e30_03 (by decide)

theorem h31_23 : s.Hit ((164:ℕ)*ε) 31 13 2 3 false :=
  (c13_23 s).hit e31_23 (by decide)

theorem h31_02 : s.Hit ((164:ℕ)*ε) 31 38 0 2 false :=
  (c38_02 s).hit e31_02 (by decide)

theorem h31_01 : s.Hit ((224:ℕ)*ε) 31 9 0 1 false :=
  (c9_01 s).hit e31_01 (by decide)

theorem h31_13 : s.Hit ((224:ℕ)*ε) 31 33 1 3 false :=
  (c33_13 s).hit e31_13 (by decide)

theorem h32_12 : s.Hit ((164:ℕ)*ε) 32 28 1 2 false :=
  (c28_12 s).hit e32_12 (by decide)

theorem h32_01 : s.Hit ((164:ℕ)*ε) 32 8 0 1 false :=
  (c8_01 s).hit e32_01 (by decide)

theorem h32_03 : s.Hit ((164:ℕ)*ε) 32 28 0 3 false :=
  (c28_03 s).hit e32_03 (by decide)

theorem h32_23 : s.Hit ((224:ℕ)*ε) 32 6 2 3 false :=
  (c6_23 s).hit e32_23 (by decide)

theorem h33_03 : s.Hit ((224:ℕ)*ε) 33 27 0 3 false :=
  (c27_03 s).hit e33_03 (by decide)

theorem h33_13 : s.Hit ((164:ℕ)*ε) 33 37 1 3 false :=
  (c37_13 s).hit e33_13 (by decide)

theorem h33_12 : s.Hit ((224:ℕ)*ε) 33 27 1 2 false :=
  (c27_12 s).hit e33_12 (by decide)

theorem h33_02 : s.Hit ((224:ℕ)*ε) 33 44 0 2 false :=
  (c44_02 s).hit e33_02 (by decide)

theorem h34_02 : s.Hit ((224:ℕ)*ε) 34 44 0 2 false :=
  (c44_02 s).hit e34_02 (by decide)

theorem h34_23 : s.Hit ((224:ℕ)*ε) 34 15 2 3 false :=
  (c15_23 s).hit e34_23 (by decide)

theorem h34_03 : s.Hit ((164:ℕ)*ε) 34 32 0 3 false :=
  (c32_03 s).hit e34_03 (by decide)

theorem h34_01 : s.Hit ((224:ℕ)*ε) 34 15 0 1 false :=
  (c15_01 s).hit e34_01 (by decide)

theorem h35_02 : s.Hit ((224:ℕ)*ε) 35 34 0 2 false :=
  (c34_02 s).hit e35_02 (by decide)

theorem h35_01 : s.Hit ((224:ℕ)*ε) 35 16 0 1 false :=
  (c16_01 s).hit e35_01 (by decide)

theorem h35_13 : s.Hit ((224:ℕ)*ε) 35 34 1 3 false :=
  (c34_13 s).hit e35_13 (by decide)

theorem h35_23 : s.Hit ((164:ℕ)*ε) 35 10 2 3 false :=
  (c10_23 s).hit e35_23 (by decide)

theorem h36_12 : s.Hit ((164:ℕ)*ε) 36 28 1 2 false :=
  (c28_12 s).hit e36_12 (by decide)

theorem h36_23 : s.Hit ((224:ℕ)*ε) 36 9 2 3 false :=
  (c9_23 s).hit e36_23 (by decide)

theorem h36_13 : s.Hit ((224:ℕ)*ε) 36 39 1 3 false :=
  (c39_13 s).hit e36_13 (by decide)

theorem h36_03 : s.Hit ((164:ℕ)*ε) 36 28 0 3 false :=
  (c28_03 s).hit e36_03 (by decide)

theorem h36_01 : s.Hit ((224:ℕ)*ε) 36 9 0 1 false :=
  (c9_01 s).hit e36_01 (by decide)

theorem h37_01 : s.Hit ((224:ℕ)*ε) 37 9 0 1 false :=
  (c9_01 s).hit e37_01 (by decide)

theorem h37_03 : s.Hit ((224:ℕ)*ε) 37 27 0 3 false :=
  (c27_03 s).hit e37_03 (by decide)

theorem h37_23 : s.Hit ((224:ℕ)*ε) 37 9 2 3 false :=
  (c9_23 s).hit e37_23 (by decide)

theorem h37_12 : s.Hit ((224:ℕ)*ε) 37 27 1 2 false :=
  (c27_12 s).hit e37_12 (by decide)

theorem h38_23 : s.Hit ((224:ℕ)*ε) 38 9 2 3 false :=
  (c9_23 s).hit e38_23 (by decide)

theorem h38_03 : s.Hit ((164:ℕ)*ε) 38 25 0 3 false :=
  (c25_03 s).hit e38_03 (by decide)

theorem h38_01 : s.Hit ((224:ℕ)*ε) 38 9 0 1 false :=
  (c9_01 s).hit e38_01 (by decide)

theorem h38_12 : s.Hit ((164:ℕ)*ε) 38 25 1 2 false :=
  (c25_12 s).hit e38_12 (by decide)

theorem h39_02 : s.Hit ((164:ℕ)*ε) 39 36 0 2 false :=
  (c36_02 s).hit e39_02 (by decide)

theorem h39_01 : s.Hit ((224:ℕ)*ε) 39 12 0 1 false :=
  (c12_01 s).hit e39_01 (by decide)

theorem h39_13 : s.Hit ((164:ℕ)*ε) 39 36 1 3 false :=
  (c36_13 s).hit e39_13 (by decide)

theorem h39_23 : s.Hit ((224:ℕ)*ε) 39 12 2 3 false :=
  (c12_23 s).hit e39_23 (by decide)

theorem h40_02 : s.Hit ((164:ℕ)*ε) 40 37 0 2 false :=
  (c37_02 s).hit e40_02 (by decide)

theorem h40_01 : s.Hit ((164:ℕ)*ε) 40 10 0 1 false :=
  (c10_01 s).hit e40_01 (by decide)

theorem h40_12 : s.Hit ((284:ℕ)*ε) 40 20 1 2 false :=
  (c20_12 s).hit e40_12 (by decide)

theorem h40_03 : s.Hit ((224:ℕ)*ε) 40 27 0 3 false :=
  (c27_03 s).hit e40_03 (by decide)

theorem h41_03 : s.Hit ((224:ℕ)*ε) 41 27 0 3 false :=
  (c27_03 s).hit e41_03 (by decide)

theorem h41_13 : s.Hit ((164:ℕ)*ε) 41 43 1 3 false :=
  (c43_13 s).hit e41_13 (by decide)

theorem h41_12 : s.Hit ((284:ℕ)*ε) 41 20 1 2 false :=
  (c20_12 s).hit e41_12 (by decide)

theorem h41_02 : s.Hit ((164:ℕ)*ε) 41 43 0 2 false :=
  (c43_02 s).hit e41_02 (by decide)

theorem h42_01 : s.Hit ((224:ℕ)*ε) 42 14 0 1 false :=
  (c14_01 s).hit e42_01 (by decide)

theorem h42_12 : s.Hit ((224:ℕ)*ε) 42 27 1 2 false :=
  (c27_12 s).hit e42_12 (by decide)

theorem h42_23 : s.Hit ((224:ℕ)*ε) 42 14 2 3 false :=
  (c14_23 s).hit e42_23 (by decide)

theorem h42_03 : s.Hit ((224:ℕ)*ε) 42 27 0 3 false :=
  (c27_03 s).hit e42_03 (by decide)

theorem h43_23 : s.Hit ((224:ℕ)*ε) 43 14 2 3 false :=
  (c14_23 s).hit e43_23 (by decide)

theorem h43_12 : s.Hit ((164:ℕ)*ε) 43 25 1 2 false :=
  (c25_12 s).hit e43_12 (by decide)

theorem h43_01 : s.Hit ((224:ℕ)*ε) 43 14 0 1 false :=
  (c14_01 s).hit e43_01 (by decide)

theorem h43_03 : s.Hit ((164:ℕ)*ε) 43 25 0 3 false :=
  (c25_03 s).hit e43_03 (by decide)

theorem h44_23 : s.Hit ((164:ℕ)*ε) 44 4 2 3 false :=
  (c4_23 s).hit e44_23 (by decide)

theorem h44_02 : s.Hit ((164:ℕ)*ε) 44 38 0 2 false :=
  (c38_02 s).hit e44_02 (by decide)

theorem h44_03 : s.Hit ((224:ℕ)*ε) 44 30 0 3 false :=
  (c30_03 s).hit e44_03 (by decide)

theorem h44_12 : s.Hit ((224:ℕ)*ε) 44 30 1 2 false :=
  (c30_12 s).hit e44_12 (by decide)

theorem h44_01 : s.Hit ((224:ℕ)*ε) 44 4 0 1 false :=
  (c4_01 s).hit e44_01 (by decide)

theorem h45_23 : s.Hit ((164:ℕ)*ε) 45 8 2 3 false :=
  (c8_23 s).hit e45_23 (by decide)

theorem h45_03 : s.Hit ((284:ℕ)*ε) 45 19 0 3 false :=
  (c19_03 s).hit e45_03 (by decide)

theorem h45_01 : s.Hit ((224:ℕ)*ε) 45 4 0 1 false :=
  (c4_01 s).hit e45_01 (by decide)

theorem h45_12 : s.Hit ((224:ℕ)*ε) 45 23 1 2 false :=
  (c23_12 s).hit e45_12 (by decide)

theorem h46_23 : s.Hit ((224:ℕ)*ε) 46 6 2 3 false :=
  (c6_23 s).hit e46_23 (by decide)

theorem h46_03 : s.Hit ((284:ℕ)*ε) 46 19 0 3 false :=
  (c19_03 s).hit e46_03 (by decide)

theorem h46_02 : s.Hit ((284:ℕ)*ε) 46 33 0 2 false :=
  (c33_02 s).hit e46_02 (by decide)

theorem h46_12 : s.Hit ((284:ℕ)*ε) 46 19 1 2 false :=
  (c19_12 s).hit e46_12 (by decide)

theorem h46_13 : s.Hit ((224:ℕ)*ε) 46 33 1 3 false :=
  (c33_13 s).hit e46_13 (by decide)

theorem h47_13 : s.Hit ((224:ℕ)*ε) 47 33 1 3 false :=
  (c33_13 s).hit e47_13 (by decide)

theorem h47_01 : s.Hit ((224:ℕ)*ε) 47 6 0 1 false :=
  (c6_01 s).hit e47_01 (by decide)

theorem h47_02 : s.Hit ((284:ℕ)*ε) 47 33 0 2 false :=
  (c33_02 s).hit e47_02 (by decide)

theorem h47_23 : s.Hit ((344:ℕ)*ε) 47 17 2 3 false :=
  (c17_23 s).hit e47_23 (by decide)

theorem h48_03 : s.Hit ((224:ℕ)*ε) 48 23 0 3 false :=
  (c23_03 s).hit e48_03 (by decide)

theorem h48_13 : s.Hit ((284:ℕ)*ε) 48 41 1 3 false :=
  (c41_13 s).hit e48_13 (by decide)

theorem h48_01 : s.Hit ((464:ℕ)*ε) 48 17 0 1 false :=
  (c17_01 s).hit e48_01 (by decide)

theorem h48_23 : s.Hit ((344:ℕ)*ε) 48 17 2 3 false :=
  (c17_23 s).hit e48_23 (by decide)

theorem h49_23 : s.Hit ((344:ℕ)*ε) 49 17 2 3 false :=
  (c17_23 s).hit e49_23 (by decide)

theorem h49_12 : s.Hit ((224:ℕ)*ε) 49 23 1 2 false :=
  (c23_12 s).hit e49_12 (by decide)

theorem h49_01 : s.Hit ((464:ℕ)*ε) 49 17 0 1 false :=
  (c17_01 s).hit e49_01 (by decide)

theorem h49_03 : s.Hit ((284:ℕ)*ε) 49 19 0 3 false :=
  (c19_03 s).hit e49_03 (by decide)

theorem h50_02 : s.Hit ((164:ℕ)*ε) 50 38 0 2 false :=
  (c38_02 s).hit e50_02 (by decide)

theorem h50_03 : s.Hit ((224:ℕ)*ε) 50 23 0 3 false :=
  (c23_03 s).hit e50_03 (by decide)

theorem h50_13 : s.Hit ((164:ℕ)*ε) 50 38 1 3 false :=
  (c38_13 s).hit e50_13 (by decide)

theorem h50_12 : s.Hit ((224:ℕ)*ε) 50 23 1 2 false :=
  (c23_12 s).hit e50_12 (by decide)

theorem h51_02 : s.Hit ((224:ℕ)*ε) 51 41 0 2 false :=
  (c41_02 s).hit e51_02 (by decide)

theorem h51_12 : s.Hit ((224:ℕ)*ε) 51 23 1 2 false :=
  (c23_12 s).hit e51_12 (by decide)

theorem h51_13 : s.Hit ((224:ℕ)*ε) 51 33 1 3 false :=
  (c33_13 s).hit e51_13 (by decide)

theorem h51_03 : s.Hit ((224:ℕ)*ε) 51 23 0 3 false :=
  (c23_03 s).hit e51_03 (by decide)

theorem h52_01 : s.Hit ((164:ℕ)*ε) 52 8 0 1 false :=
  (c8_01 s).hit e52_01 (by decide)

theorem h52_03 : s.Hit ((224:ℕ)*ε) 52 27 0 3 false :=
  (c27_03 s).hit e52_03 (by decide)

theorem h52_23 : s.Hit ((164:ℕ)*ε) 52 8 2 3 false :=
  (c8_23 s).hit e52_23 (by decide)

theorem h52_12 : s.Hit ((224:ℕ)*ε) 52 27 1 2 false :=
  (c27_12 s).hit e52_12 (by decide)

theorem h53_23 : s.Hit ((164:ℕ)*ε) 53 8 2 3 false :=
  (c8_23 s).hit e53_23 (by decide)

theorem h53_03 : s.Hit ((164:ℕ)*ε) 53 25 0 3 false :=
  (c25_03 s).hit e53_03 (by decide)

theorem h53_01 : s.Hit ((164:ℕ)*ε) 53 8 0 1 false :=
  (c8_01 s).hit e53_01 (by decide)

theorem h53_12 : s.Hit ((164:ℕ)*ε) 53 25 1 2 false :=
  (c25_12 s).hit e53_12 (by decide)

theorem h54_23 : s.Hit ((164:ℕ)*ε) 54 8 2 3 false :=
  (c8_23 s).hit e54_23 (by decide)

theorem h54_03 : s.Hit ((164:ℕ)*ε) 54 24 0 3 false :=
  (c24_03 s).hit e54_03 (by decide)

theorem h54_01 : s.Hit ((164:ℕ)*ε) 54 8 0 1 false :=
  (c8_01 s).hit e54_01 (by decide)

theorem h54_12 : s.Hit ((164:ℕ)*ε) 54 24 1 2 false :=
  (c24_12 s).hit e54_12 (by decide)

theorem h55_13 : s.Hit ((164:ℕ)*ε) 55 38 1 3 false :=
  (c38_13 s).hit e55_13 (by decide)

theorem h55_03 : s.Hit ((224:ℕ)*ε) 55 29 0 3 false :=
  (c29_03 s).hit e55_03 (by decide)

theorem h55_02 : s.Hit ((164:ℕ)*ε) 55 38 0 2 false :=
  (c38_02 s).hit e55_02 (by decide)

theorem h55_12 : s.Hit ((224:ℕ)*ε) 55 29 1 2 false :=
  (c29_12 s).hit e55_12 (by decide)

theorem h56_02 : s.Hit ((164:ℕ)*ε) 56 38 0 2 false :=
  (c38_02 s).hit e56_02 (by decide)

theorem h56_03 : s.Hit ((164:ℕ)*ε) 56 18 0 3 false :=
  (c18_03 s).hit e56_03 (by decide)

theorem h56_13 : s.Hit ((164:ℕ)*ε) 56 38 1 3 false :=
  (c38_13 s).hit e56_13 (by decide)

theorem h56_12 : s.Hit ((484:ℕ)*ε) 56 21 1 2 false :=
  (c21_12 s).hit e56_12 (by decide)

theorem h57_02 : s.Hit ((224:ℕ)*ε) 57 40 0 2 false :=
  (c40_02 s).hit e57_02 (by decide)

theorem h57_01 : s.Hit ((224:ℕ)*ε) 57 14 0 1 false :=
  (c14_01 s).hit e57_01 (by decide)

theorem h57_13 : s.Hit ((224:ℕ)*ε) 57 40 1 3 false :=
  (c40_13 s).hit e57_13 (by decide)

theorem h57_23 : s.Hit ((464:ℕ)*ε) 57 3 2 3 false :=
  (c3_23 s).hit e57_23 (by decide)

theorem h58_23 : s.Hit ((224:ℕ)*ε) 58 12 2 3 false :=
  (c12_23 s).hit e58_23 (by decide)

theorem h58_13 : s.Hit ((164:ℕ)*ε) 58 43 1 3 false :=
  (c43_13 s).hit e58_13 (by decide)

theorem h58_12 : s.Hit ((324:ℕ)*ε) 58 18 1 2 false :=
  (c18_12 s).hit e58_12 (by decide)

theorem h58_03 : s.Hit ((164:ℕ)*ε) 58 18 0 3 false :=
  (c18_03 s).hit e58_03 (by decide)

theorem h59_03 : s.Hit ((164:ℕ)*ε) 59 25 0 3 false :=
  (c25_03 s).hit e59_03 (by decide)

theorem h59_01 : s.Hit ((224:ℕ)*ε) 59 12 0 1 false :=
  (c12_01 s).hit e59_01 (by decide)

theorem h59_12 : s.Hit ((324:ℕ)*ε) 59 18 1 2 false :=
  (c18_12 s).hit e59_12 (by decide)

theorem h59_23 : s.Hit ((164:ℕ)*ε) 59 7 2 3 false :=
  (c7_23 s).hit e59_23 (by decide)

theorem h60_12 : s.Hit ((224:ℕ)*ε) 60 32 1 2 false :=
  (c32_12 s).hit e60_12 (by decide)

theorem h60_23 : s.Hit ((464:ℕ)*ε) 60 3 2 3 false :=
  (c3_23 s).hit e60_23 (by decide)

theorem h60_13 : s.Hit ((284:ℕ)*ε) 60 44 1 3 false :=
  (c44_13 s).hit e60_13 (by decide)

theorem h60_01 : s.Hit ((344:ℕ)*ε) 60 3 0 1 false :=
  (c3_01 s).hit e60_01 (by decide)

theorem h61_23 : s.Hit ((464:ℕ)*ε) 61 3 2 3 false :=
  (c3_23 s).hit e61_23 (by decide)

theorem h61_03 : s.Hit ((224:ℕ)*ε) 61 21 0 3 false :=
  (c21_03 s).hit e61_03 (by decide)

theorem h61_01 : s.Hit ((344:ℕ)*ε) 61 3 0 1 false :=
  (c3_01 s).hit e61_01 (by decide)

theorem h61_12 : s.Hit ((484:ℕ)*ε) 61 21 1 2 false :=
  (c21_12 s).hit e61_12 (by decide)

theorem h62_02 : s.Hit ((164:ℕ)*ε) 62 38 0 2 false :=
  (c38_02 s).hit e62_02 (by decide)

theorem h62_03 : s.Hit ((224:ℕ)*ε) 62 31 0 3 false :=
  (c31_03 s).hit e62_03 (by decide)

theorem h62_13 : s.Hit ((164:ℕ)*ε) 62 38 1 3 false :=
  (c38_13 s).hit e62_13 (by decide)

theorem h62_12 : s.Hit ((224:ℕ)*ε) 62 22 1 2 false :=
  (c22_12 s).hit e62_12 (by decide)

theorem h63_23 : s.Hit ((224:ℕ)*ε) 63 12 2 3 false :=
  (c12_23 s).hit e63_23 (by decide)

theorem h63_13 : s.Hit ((164:ℕ)*ε) 63 35 1 3 false :=
  (c35_13 s).hit e63_13 (by decide)

theorem h63_01 : s.Hit ((224:ℕ)*ε) 63 12 0 1 false :=
  (c12_01 s).hit e63_01 (by decide)

theorem h63_02 : s.Hit ((164:ℕ)*ε) 63 35 0 2 false :=
  (c35_02 s).hit e63_02 (by decide)

theorem h64_23 : s.Hit ((224:ℕ)*ε) 64 5 2 3 false :=
  (c5_23 s).hit e64_23 (by decide)

theorem h64_03 : s.Hit ((224:ℕ)*ε) 64 22 0 3 false :=
  (c22_03 s).hit e64_03 (by decide)

theorem h64_01 : s.Hit ((224:ℕ)*ε) 64 5 0 1 false :=
  (c5_01 s).hit e64_01 (by decide)

theorem h64_12 : s.Hit ((224:ℕ)*ε) 64 22 1 2 true :=
  (c22_12 s).hit e64_12 (by decide)

end
end MIPStar.Connes.Fold65.Fine
