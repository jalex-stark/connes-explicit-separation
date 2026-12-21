import Deprecated.Connes.Phase3Wing.FlowPaths

/-! Same Twine.Frame table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Wing.Flow
open Square Win Twine.Frame
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem h3_03 : s.Hit ((164:ℕ)*ε) 3 11 0 3 false :=
  (c11_03 s).hit e3_03 (by decide)

theorem h3_12 : s.Hit ((364:ℕ)*ε) 3 15 1 2 false :=
  (c15_12 s).hit e3_12 (by decide)

theorem h4_01 : s.Hit ((224:ℕ)*ε) 4 7 0 1 false :=
  (c7_01 s).hit e4_01 (by decide)

theorem h4_03 : s.Hit ((164:ℕ)*ε) 4 11 0 3 false :=
  (c11_03 s).hit e4_03 (by decide)

theorem h4_23 : s.Hit ((224:ℕ)*ε) 4 7 2 3 false :=
  (c7_23 s).hit e4_23 (by decide)

theorem h5_01 : s.Hit ((764:ℕ)*ε) 5 8 0 1 false :=
  (c8_01 s).hit e5_01 (by decide)

theorem h5_23 : s.Hit ((364:ℕ)*ε) 5 8 2 3 false :=
  (c8_23 s).hit e5_23 (by decide)

theorem h6_02 : s.Hit ((604:ℕ)*ε) 6 29 0 2 false :=
  (c29_02 s).hit e6_02 (by decide)

theorem h6_13 : s.Hit ((1244:ℕ)*ε) 6 29 1 3 false :=
  (c29_13 s).hit e6_13 (by decide)

theorem h7_12 : s.Hit ((224:ℕ)*ε) 7 14 1 2 false :=
  (c14_12 s).hit e7_12 (by decide)

theorem h7_03 : s.Hit ((224:ℕ)*ε) 7 14 0 3 false :=
  (c14_03 s).hit e7_03 (by decide)

theorem h7_13 : s.Hit ((164:ℕ)*ε) 7 31 1 3 false :=
  (c31_13 s).hit e7_13 (by decide)

theorem h8_13 : s.Hit ((424:ℕ)*ε) 8 28 1 3 false :=
  (c28_13 s).hit e8_13 (by decide)

theorem h8_02 : s.Hit ((324:ℕ)*ε) 8 28 0 2 false :=
  (c28_02 s).hit e8_02 (by decide)

theorem h9_02 : s.Hit ((224:ℕ)*ε) 9 27 0 2 false :=
  (c27_02 s).hit e9_02 (by decide)

theorem h9_03 : s.Hit ((164:ℕ)*ε) 9 17 0 3 false :=
  (c17_03 s).hit e9_03 (by decide)

theorem h9_13 : s.Hit ((224:ℕ)*ε) 9 27 1 3 false :=
  (c27_13 s).hit e9_13 (by decide)

theorem h10_01 : s.Hit ((164:ℕ)*ε) 10 6 0 1 false :=
  (c6_01 s).hit e10_01 (by decide)

theorem h10_13 : s.Hit ((164:ℕ)*ε) 10 26 1 3 false :=
  (c26_13 s).hit e10_13 (by decide)

theorem h10_02 : s.Hit ((164:ℕ)*ε) 10 26 0 2 false :=
  (c26_02 s).hit e10_02 (by decide)

theorem h10_23 : s.Hit ((164:ℕ)*ε) 10 6 2 3 false :=
  (c6_23 s).hit e10_23 (by decide)

theorem h11_01 : s.Hit ((164:ℕ)*ε) 11 6 0 1 false :=
  (c6_01 s).hit e11_01 (by decide)

theorem h11_12 : s.Hit ((164:ℕ)*ε) 11 18 1 2 false :=
  (c18_12 s).hit e11_12 (by decide)

theorem h11_03 : s.Hit ((164:ℕ)*ε) 11 18 0 3 false :=
  (c18_03 s).hit e11_03 (by decide)

theorem h11_23 : s.Hit ((164:ℕ)*ε) 11 10 2 3 false :=
  (c10_23 s).hit e11_23 (by decide)

theorem h12_01 : s.Hit ((164:ℕ)*ε) 12 5 0 1 false :=
  (c5_01 s).hit e12_01 (by decide)

theorem h12_13 : s.Hit ((164:ℕ)*ε) 12 25 1 3 false :=
  (c25_13 s).hit e12_13 (by decide)

theorem h12_02 : s.Hit ((164:ℕ)*ε) 12 25 0 2 false :=
  (c25_02 s).hit e12_02 (by decide)

theorem h12_23 : s.Hit ((164:ℕ)*ε) 12 5 2 3 false :=
  (c5_23 s).hit e12_23 (by decide)

theorem h13_01 : s.Hit ((164:ℕ)*ε) 13 4 0 1 false :=
  (c4_01 s).hit e13_01 (by decide)

theorem h13_13 : s.Hit ((224:ℕ)*ε) 13 24 1 3 false :=
  (c24_13 s).hit e13_13 (by decide)

theorem h13_02 : s.Hit ((224:ℕ)*ε) 13 24 0 2 false :=
  (c24_02 s).hit e13_02 (by decide)

theorem h14_01 : s.Hit ((164:ℕ)*ε) 14 4 0 1 false :=
  (c4_01 s).hit e14_01 (by decide)

theorem h14_23 : s.Hit ((364:ℕ)*ε) 14 4 2 3 false :=
  (c4_23 s).hit e14_23 (by decide)

theorem h15_03 : s.Hit ((364:ℕ)*ε) 15 13 0 3 false :=
  (c13_03 s).hit e15_03 (by decide)

theorem h15_12 : s.Hit ((164:ℕ)*ε) 15 13 1 2 false :=
  (c13_12 s).hit e15_12 (by decide)

theorem h16_02 : s.Hit ((224:ℕ)*ε) 16 23 0 2 false :=
  (c23_02 s).hit e16_02 (by decide)

theorem h16_12 : s.Hit ((164:ℕ)*ε) 16 13 1 2 false :=
  (c13_12 s).hit e16_12 (by decide)

theorem h16_13 : s.Hit ((224:ℕ)*ε) 16 23 1 3 false :=
  (c23_13 s).hit e16_13 (by decide)

theorem h17_03 : s.Hit ((1244:ℕ)*ε) 17 12 0 3 false :=
  (c12_03 s).hit e17_03 (by decide)

theorem h17_12 : s.Hit ((604:ℕ)*ε) 17 12 1 2 false :=
  (c12_12 s).hit e17_12 (by decide)

theorem h18_13 : s.Hit ((4044:ℕ)*ε) 18 22 1 3 false :=
  (c22_13 s).hit e18_13 (by decide)

theorem h18_02 : s.Hit ((2004:ℕ)*ε) 18 22 0 2 false :=
  (c22_02 s).hit e18_02 (by decide)

theorem h19_01 : s.Hit ((364:ℕ)*ε) 19 9 0 1 false :=
  (c9_01 s).hit e19_01 (by decide)

theorem h19_23 : s.Hit ((164:ℕ)*ε) 19 9 2 3 false :=
  (c9_23 s).hit e19_23 (by decide)

theorem h20_12 : s.Hit ((224:ℕ)*ε) 20 19 1 2 false :=
  (c19_12 s).hit e20_12 (by decide)

theorem h20_03 : s.Hit ((224:ℕ)*ε) 20 19 0 3 false :=
  (c19_03 s).hit e20_03 (by decide)

theorem h20_23 : s.Hit ((164:ℕ)*ε) 20 9 2 3 false :=
  (c9_23 s).hit e20_23 (by decide)

theorem h21_12 : s.Hit ((2044:ℕ)*ε) 21 20 1 2 false :=
  (c20_12 s).hit e21_12 (by decide)

theorem h21_03 : s.Hit ((1004:ℕ)*ε) 21 20 0 3 false :=
  (c20_03 s).hit e21_03 (by decide)

theorem h22_01 : s.Hit ((164:ℕ)*ε) 22 3 0 1 false :=
  (c3_01 s).hit e22_01 (by decide)

theorem h22_12 : s.Hit ((164:ℕ)*ε) 22 21 1 2 false :=
  (c21_12 s).hit e22_12 (by decide)

theorem h22_03 : s.Hit ((164:ℕ)*ε) 22 21 0 3 false :=
  (c21_03 s).hit e22_03 (by decide)

theorem h22_23 : s.Hit ((164:ℕ)*ε) 22 3 2 3 false :=
  (c3_23 s).hit e22_23 (by decide)

theorem h23_02 : s.Hit ((324:ℕ)*ε) 23 28 0 2 false :=
  (c28_02 s).hit e23_02 (by decide)

theorem h23_03 : s.Hit ((384:ℕ)*ε) 23 16 0 3 false :=
  (c16_03 s).hit e23_03 (by decide)

theorem h23_12 : s.Hit ((484:ℕ)*ε) 23 16 1 2 false :=
  (c16_12 s).hit e23_12 (by decide)

theorem h23_13 : s.Hit ((424:ℕ)*ε) 23 28 1 3 false :=
  (c28_13 s).hit e23_13 (by decide)

theorem h24_13 : s.Hit ((224:ℕ)*ε) 24 24 1 3 false :=
  (c24_13 s).hit e24_13 (by decide)

theorem h24_03 : s.Hit ((224:ℕ)*ε) 24 14 0 3 false :=
  (c14_03 s).hit e24_03 (by decide)

theorem h24_02 : s.Hit ((224:ℕ)*ε) 24 24 0 2 false :=
  (c24_02 s).hit e24_02 (by decide)

theorem h24_12 : s.Hit ((364:ℕ)*ε) 24 15 1 2 false :=
  (c15_12 s).hit e24_12 (by decide)

theorem h25_23 : s.Hit ((364:ℕ)*ε) 25 4 2 3 false :=
  (c4_23 s).hit e25_23 (by decide)

theorem h25_02 : s.Hit ((324:ℕ)*ε) 25 28 0 2 false :=
  (c28_02 s).hit e25_02 (by decide)

theorem h25_01 : s.Hit ((164:ℕ)*ε) 25 4 0 1 false :=
  (c4_01 s).hit e25_01 (by decide)

theorem h25_13 : s.Hit ((164:ℕ)*ε) 25 31 1 3 false :=
  (c31_13 s).hit e25_13 (by decide)

theorem h26_02 : s.Hit ((224:ℕ)*ε) 26 24 0 2 false :=
  (c24_02 s).hit e26_02 (by decide)

theorem h26_03 : s.Hit ((164:ℕ)*ε) 26 11 0 3 false :=
  (c11_03 s).hit e26_03 (by decide)

theorem h26_13 : s.Hit ((224:ℕ)*ε) 26 24 1 3 false :=
  (c24_13 s).hit e26_13 (by decide)

theorem h26_12 : s.Hit ((604:ℕ)*ε) 26 12 1 2 false :=
  (c12_12 s).hit e26_12 (by decide)

theorem h27_13 : s.Hit ((164:ℕ)*ε) 27 25 1 3 false :=
  (c25_13 s).hit e27_13 (by decide)

theorem h27_03 : s.Hit ((224:ℕ)*ε) 27 19 0 3 false :=
  (c19_03 s).hit e27_03 (by decide)

theorem h27_02 : s.Hit ((164:ℕ)*ε) 27 25 0 2 false :=
  (c25_02 s).hit e27_02 (by decide)

theorem h27_12 : s.Hit ((224:ℕ)*ε) 27 19 1 2 false :=
  (c19_12 s).hit e27_12 (by decide)

theorem h28_01 : s.Hit ((764:ℕ)*ε) 28 8 0 1 false :=
  (c8_01 s).hit e28_01 (by decide)

theorem h28_12 : s.Hit ((484:ℕ)*ε) 28 16 1 2 false :=
  (c16_12 s).hit e28_12 (by decide)

theorem h28_23 : s.Hit ((364:ℕ)*ε) 28 8 2 3 false :=
  (c8_23 s).hit e28_23 (by decide)

theorem h28_03 : s.Hit ((1884:ℕ)*ε) 28 15 0 3 false :=
  (c15_03 s).hit e28_03 (by decide)

theorem h29_23 : s.Hit ((164:ℕ)*ε) 29 6 2 3 false :=
  (c6_23 s).hit e29_23 (by decide)

theorem h29_03 : s.Hit ((224:ℕ)*ε) 29 14 0 3 false :=
  (c14_03 s).hit e29_03 (by decide)

theorem h29_01 : s.Hit ((164:ℕ)*ε) 29 6 0 1 false :=
  (c6_01 s).hit e29_01 (by decide)

theorem h29_12 : s.Hit ((364:ℕ)*ε) 29 15 1 2 false :=
  (c15_12 s).hit e29_12 (by decide)

theorem h30_02 : s.Hit ((324:ℕ)*ε) 30 28 0 2 false :=
  (c28_02 s).hit e30_02 (by decide)

theorem h30_03 : s.Hit ((1244:ℕ)*ε) 30 12 0 3 false :=
  (c12_03 s).hit e30_03 (by decide)

theorem h30_13 : s.Hit ((424:ℕ)*ε) 30 28 1 3 false :=
  (c28_13 s).hit e30_13 (by decide)

theorem h30_12 : s.Hit ((604:ℕ)*ε) 30 12 1 2 false :=
  (c12_12 s).hit e30_12 (by decide)

theorem h31_03 : s.Hit ((224:ℕ)*ε) 31 19 0 3 false :=
  (c19_03 s).hit e31_03 (by decide)

theorem h31_01 : s.Hit ((364:ℕ)*ε) 31 9 0 1 false :=
  (c9_01 s).hit e31_01 (by decide)

theorem h31_12 : s.Hit ((224:ℕ)*ε) 31 19 1 2 false :=
  (c19_12 s).hit e31_12 (by decide)

theorem h31_23 : s.Hit ((224:ℕ)*ε) 31 7 2 3 false :=
  (c7_23 s).hit e31_23 (by decide)

theorem h32_23 : s.Hit ((224:ℕ)*ε) 32 7 2 3 false :=
  (c7_23 s).hit e32_23 (by decide)

theorem h32_12 : s.Hit ((364:ℕ)*ε) 32 15 1 2 false :=
  (c15_12 s).hit e32_12 (by decide)

theorem h32_01 : s.Hit ((224:ℕ)*ε) 32 7 0 1 false :=
  (c7_01 s).hit e32_01 (by decide)

theorem h32_03 : s.Hit ((1004:ℕ)*ε) 32 20 0 3 false :=
  (c20_03 s).hit e32_03 (by decide)

theorem h33_03 : s.Hit ((1004:ℕ)*ε) 33 20 0 3 false :=
  (c20_03 s).hit e33_03 (by decide)

theorem h33_01 : s.Hit ((364:ℕ)*ε) 33 9 0 1 false :=
  (c9_01 s).hit e33_01 (by decide)

theorem h33_12 : s.Hit ((2044:ℕ)*ε) 33 20 1 2 false :=
  (c20_12 s).hit e33_12 (by decide)

theorem h33_23 : s.Hit ((364:ℕ)*ε) 33 8 2 3 false :=
  (c8_23 s).hit e33_23 (by decide)

theorem h34_02 : s.Hit ((164:ℕ)*ε) 34 26 0 2 false :=
  (c26_02 s).hit e34_02 (by decide)

theorem h34_01 : s.Hit ((764:ℕ)*ε) 34 8 0 1 false :=
  (c8_01 s).hit e34_01 (by decide)

theorem h34_13 : s.Hit ((164:ℕ)*ε) 34 26 1 3 false :=
  (c26_13 s).hit e34_13 (by decide)

theorem h34_23 : s.Hit ((364:ℕ)*ε) 34 8 2 3 false :=
  (c8_23 s).hit e34_23 (by decide)

theorem h35_02 : s.Hit ((324:ℕ)*ε) 35 28 0 2 false :=
  (c28_02 s).hit e35_02 (by decide)

theorem h35_03 : s.Hit ((164:ℕ)*ε) 35 11 0 3 false :=
  (c11_03 s).hit e35_03 (by decide)

theorem h35_13 : s.Hit ((424:ℕ)*ε) 35 28 1 3 false :=
  (c28_13 s).hit e35_13 (by decide)

theorem h35_12 : s.Hit ((404:ℕ)*ε) 35 11 1 2 false :=
  (c11_12 s).hit e35_12 (by decide)

theorem h36_23 : s.Hit ((224:ℕ)*ε) 36 7 2 3 false :=
  (c7_23 s).hit e36_23 (by decide)

theorem h36_13 : s.Hit ((224:ℕ)*ε) 36 23 1 3 false :=
  (c23_13 s).hit e36_13 (by decide)

theorem h36_01 : s.Hit ((224:ℕ)*ε) 36 7 0 1 false :=
  (c7_01 s).hit e36_01 (by decide)

theorem h36_02 : s.Hit ((224:ℕ)*ε) 36 23 0 2 false :=
  (c23_02 s).hit e36_02 (by decide)

theorem h36_12 : s.Hit ((404:ℕ)*ε) 36 11 1 2 false :=
  (c11_12 s).hit e36_12 (by decide)

theorem h37_23 : s.Hit ((164:ℕ)*ε) 37 5 2 3 false :=
  (c5_23 s).hit e37_23 (by decide)

theorem h37_03 : s.Hit ((224:ℕ)*ε) 37 14 0 3 false :=
  (c14_03 s).hit e37_03 (by decide)

theorem h37_01 : s.Hit ((164:ℕ)*ε) 37 5 0 1 false :=
  (c5_01 s).hit e37_01 (by decide)

theorem h37_12 : s.Hit ((224:ℕ)*ε) 37 14 1 2 false :=
  (c14_12 s).hit e37_12 (by decide)

theorem h38_13 : s.Hit ((164:ℕ)*ε) 38 25 1 3 false :=
  (c25_13 s).hit e38_13 (by decide)

theorem h38_03 : s.Hit ((384:ℕ)*ε) 38 16 0 3 false :=
  (c16_03 s).hit e38_03 (by decide)

theorem h38_02 : s.Hit ((164:ℕ)*ε) 38 25 0 2 false :=
  (c25_02 s).hit e38_02 (by decide)

theorem h38_12 : s.Hit ((484:ℕ)*ε) 38 16 1 2 false :=
  (c16_12 s).hit e38_12 (by decide)

theorem h39_23 : s.Hit ((364:ℕ)*ε) 39 4 2 3 false :=
  (c4_23 s).hit e39_23 (by decide)

theorem h39_02 : s.Hit ((224:ℕ)*ε) 39 23 0 2 false :=
  (c23_02 s).hit e39_02 (by decide)

theorem h39_01 : s.Hit ((164:ℕ)*ε) 39 4 0 1 false :=
  (c4_01 s).hit e39_01 (by decide)

theorem h39_13 : s.Hit ((804:ℕ)*ε) 39 30 1 3 false :=
  (c30_13 s).hit e39_13 (by decide)

theorem h40_23 : s.Hit ((164:ℕ)*ε) 40 6 2 3 false :=
  (c6_23 s).hit e40_23 (by decide)

theorem h40_03 : s.Hit ((164:ℕ)*ε) 40 17 0 3 false :=
  (c17_03 s).hit e40_03 (by decide)

theorem h40_01 : s.Hit ((164:ℕ)*ε) 40 6 0 1 false :=
  (c6_01 s).hit e40_01 (by decide)

theorem h40_12 : s.Hit ((284:ℕ)*ε) 40 17 1 2 false :=
  (c17_12 s).hit e40_12 (by decide)

theorem h41_02 : s.Hit ((224:ℕ)*ε) 41 27 0 2 false :=
  (c27_02 s).hit e41_02 (by decide)

theorem h41_01 : s.Hit ((224:ℕ)*ε) 41 7 0 1 false :=
  (c7_01 s).hit e41_01 (by decide)

theorem h41_13 : s.Hit ((224:ℕ)*ε) 41 27 1 3 false :=
  (c27_13 s).hit e41_13 (by decide)

theorem h41_23 : s.Hit ((224:ℕ)*ε) 41 7 2 3 false :=
  (c7_23 s).hit e41_23 (by decide)

theorem h42_03 : s.Hit ((164:ℕ)*ε) 42 18 0 3 false :=
  (c18_03 s).hit e42_03 (by decide)

theorem h42_12 : s.Hit ((164:ℕ)*ε) 42 18 1 2 false :=
  (c18_12 s).hit e42_12 (by decide)

theorem h42_23 : s.Hit ((364:ℕ)*ε) 42 8 2 3 false :=
  (c8_23 s).hit e42_23 (by decide)

theorem h43_13 : s.Hit ((1244:ℕ)*ε) 43 29 1 3 false :=
  (c29_13 s).hit e43_13 (by decide)

theorem h43_12 : s.Hit ((284:ℕ)*ε) 43 17 1 2 false :=
  (c17_12 s).hit e43_12 (by decide)

theorem h43_02 : s.Hit ((604:ℕ)*ε) 43 29 0 2 false :=
  (c29_02 s).hit e43_02 (by decide)

theorem h43_03 : s.Hit ((164:ℕ)*ε) 43 21 0 3 false :=
  (c21_03 s).hit e43_03 (by decide)

theorem h44_01 : s.Hit ((164:ℕ)*ε) 44 6 0 1 false :=
  (c6_01 s).hit e44_01 (by decide)

theorem h44_02 : s.Hit ((604:ℕ)*ε) 44 29 0 2 false :=
  (c29_02 s).hit e44_02 (by decide)

theorem h44_23 : s.Hit ((164:ℕ)*ε) 44 10 2 3 false :=
  (c10_23 s).hit e44_23 (by decide)

theorem h44_13 : s.Hit ((224:ℕ)*ε) 44 27 1 3 false :=
  (c27_13 s).hit e44_13 (by decide)

theorem h45_02 : s.Hit ((224:ℕ)*ε) 45 27 0 2 false :=
  (c27_02 s).hit e45_02 (by decide)

theorem h45_01 : s.Hit ((164:ℕ)*ε) 45 3 0 1 false :=
  (c3_01 s).hit e45_01 (by decide)

theorem h45_13 : s.Hit ((224:ℕ)*ε) 45 27 1 3 false :=
  (c27_13 s).hit e45_13 (by decide)

theorem h45_23 : s.Hit ((164:ℕ)*ε) 45 3 2 3 false :=
  (c3_23 s).hit e45_23 (by decide)

theorem h45_12 : s.Hit ((284:ℕ)*ε) 45 17 1 2 false :=
  (c17_12 s).hit e45_12 (by decide)

theorem h46_13 : s.Hit ((1244:ℕ)*ε) 46 29 1 3 false :=
  (c29_13 s).hit e46_13 (by decide)

theorem h46_12 : s.Hit ((484:ℕ)*ε) 46 16 1 2 false :=
  (c16_12 s).hit e46_12 (by decide)

theorem h46_02 : s.Hit ((604:ℕ)*ε) 46 29 0 2 false :=
  (c29_02 s).hit e46_02 (by decide)

theorem h46_03 : s.Hit ((384:ℕ)*ε) 46 16 0 3 false :=
  (c16_03 s).hit e46_03 (by decide)

theorem h47_12 : s.Hit ((164:ℕ)*ε) 47 21 1 2 false :=
  (c21_12 s).hit e47_12 (by decide)

theorem h47_02 : s.Hit ((324:ℕ)*ε) 47 28 0 2 false :=
  (c28_02 s).hit e47_02 (by decide)

theorem h47_03 : s.Hit ((164:ℕ)*ε) 47 21 0 3 false :=
  (c21_03 s).hit e47_03 (by decide)

theorem h47_13 : s.Hit ((424:ℕ)*ε) 47 28 1 3 false :=
  (c28_13 s).hit e47_13 (by decide)

theorem h48_03 : s.Hit ((364:ℕ)*ε) 48 13 0 3 false :=
  (c13_03 s).hit e48_03 (by decide)

theorem h48_13 : s.Hit ((804:ℕ)*ε) 48 30 1 3 false :=
  (c30_13 s).hit e48_13 (by decide)

theorem h48_12 : s.Hit ((164:ℕ)*ε) 48 13 1 2 false :=
  (c13_12 s).hit e48_12 (by decide)

theorem h48_02 : s.Hit ((1904:ℕ)*ε) 48 30 0 2 false :=
  (c30_02 s).hit e48_02 (by decide)

theorem h49_02 : s.Hit ((1904:ℕ)*ε) 49 30 0 2 false :=
  (c30_02 s).hit e49_02 (by decide)

theorem h49_13 : s.Hit ((804:ℕ)*ε) 49 30 1 3 false :=
  (c30_13 s).hit e49_13 (by decide)

theorem h49_03 : s.Hit ((1884:ℕ)*ε) 49 15 0 3 false :=
  (c15_03 s).hit e49_03 (by decide)

theorem h50_02 : s.Hit ((604:ℕ)*ε) 50 29 0 2 false :=
  (c29_02 s).hit e50_02 (by decide)

theorem h50_03 : s.Hit ((1884:ℕ)*ε) 50 15 0 3 false :=
  (c15_03 s).hit e50_03 (by decide)

theorem h50_13 : s.Hit ((1244:ℕ)*ε) 50 29 1 3 false :=
  (c29_13 s).hit e50_13 (by decide)

theorem h50_12 : s.Hit ((604:ℕ)*ε) 50 12 1 2 false :=
  (c12_12 s).hit e50_12 (by decide)

theorem h51_12 : s.Hit ((604:ℕ)*ε) 51 12 1 2 false :=
  (c12_12 s).hit e51_12 (by decide)

theorem h51_13 : s.Hit ((164:ℕ)*ε) 51 25 1 3 false :=
  (c25_13 s).hit e51_13 (by decide)

theorem h51_03 : s.Hit ((1244:ℕ)*ε) 51 12 0 3 false :=
  (c12_03 s).hit e51_03 (by decide)

theorem h51_02 : s.Hit ((2004:ℕ)*ε) 51 22 0 2 false :=
  (c22_02 s).hit e51_02 (by decide)

theorem h52_02 : s.Hit ((2004:ℕ)*ε) 52 22 0 2 false :=
  (c22_02 s).hit e52_02 (by decide)

theorem h52_01 : s.Hit ((164:ℕ)*ε) 52 5 0 1 false :=
  (c5_01 s).hit e52_01 (by decide)

theorem h52_13 : s.Hit ((4044:ℕ)*ε) 52 22 1 3 false :=
  (c22_13 s).hit e52_13 (by decide)

theorem h52_23 : s.Hit ((164:ℕ)*ε) 52 5 2 3 true :=
  (c5_23 s).hit e52_23 (by decide)

end
end MIPStar.Connes.Phase3Wing.Flow
