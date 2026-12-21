import Deprecated.Connes.Phase3Gap.FlowBraidPaths

/-! Same Braid.Frame table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.FlowBraid
open Square Win Braid.Frame
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem h3_01 : s.Hit ((164:ℕ)*ε) 3 8 0 1 false :=
  (c8_01 s).hit e3_01 (by decide)

theorem h3_13 : s.Hit ((224:ℕ)*ε) 3 28 1 3 false :=
  (c28_13 s).hit e3_13 (by decide)

theorem h3_02 : s.Hit ((224:ℕ)*ε) 3 28 0 2 false :=
  (c28_02 s).hit e3_02 (by decide)

theorem h4_01 : s.Hit ((164:ℕ)*ε) 4 8 0 1 false :=
  (c8_01 s).hit e4_01 (by decide)

theorem h4_23 : s.Hit ((364:ℕ)*ε) 4 8 2 3 false :=
  (c8_23 s).hit e4_23 (by decide)

theorem h5_01 : s.Hit ((224:ℕ)*ε) 5 9 0 1 false :=
  (c9_01 s).hit e5_01 (by decide)

theorem h5_12 : s.Hit ((164:ℕ)*ε) 5 17 1 2 false :=
  (c17_12 s).hit e5_12 (by decide)

theorem h5_23 : s.Hit ((224:ℕ)*ε) 5 9 2 3 false :=
  (c9_23 s).hit e5_23 (by decide)

theorem h6_12 : s.Hit ((164:ℕ)*ε) 6 17 1 2 false :=
  (c17_12 s).hit e6_12 (by decide)

theorem h6_03 : s.Hit ((364:ℕ)*ε) 6 17 0 3 false :=
  (c17_03 s).hit e6_03 (by decide)

theorem h7_01 : s.Hit ((164:ℕ)*ε) 7 10 0 1 false :=
  (c10_01 s).hit e7_01 (by decide)

theorem h7_03 : s.Hit ((164:ℕ)*ε) 7 16 0 3 false :=
  (c16_03 s).hit e7_03 (by decide)

theorem h7_12 : s.Hit ((164:ℕ)*ε) 7 16 1 2 false :=
  (c16_12 s).hit e7_12 (by decide)

theorem h7_23 : s.Hit ((164:ℕ)*ε) 7 10 2 3 false :=
  (c10_23 s).hit e7_23 (by decide)

theorem h8_02 : s.Hit ((604:ℕ)*ε) 8 27 0 2 false :=
  (c27_02 s).hit e8_02 (by decide)

theorem h8_13 : s.Hit ((484:ℕ)*ε) 8 27 1 3 false :=
  (c27_13 s).hit e8_13 (by decide)

theorem h9_02 : s.Hit ((164:ℕ)*ε) 9 26 0 2 false :=
  (c26_02 s).hit e9_02 (by decide)

theorem h9_12 : s.Hit ((164:ℕ)*ε) 9 15 1 2 false :=
  (c15_12 s).hit e9_12 (by decide)

theorem h9_03 : s.Hit ((164:ℕ)*ε) 9 15 0 3 false :=
  (c15_03 s).hit e9_03 (by decide)

theorem h9_13 : s.Hit ((164:ℕ)*ε) 9 26 1 3 false :=
  (c26_13 s).hit e9_13 (by decide)

theorem h10_01 : s.Hit ((224:ℕ)*ε) 10 7 0 1 false :=
  (c7_01 s).hit e10_01 (by decide)

theorem h10_02 : s.Hit ((164:ℕ)*ε) 10 25 0 2 false :=
  (c25_02 s).hit e10_02 (by decide)

theorem h10_23 : s.Hit ((224:ℕ)*ε) 10 7 2 3 false :=
  (c7_23 s).hit e10_23 (by decide)

theorem h11_01 : s.Hit ((224:ℕ)*ε) 11 11 0 1 false :=
  (c11_01 s).hit e11_01 (by decide)

theorem h11_13 : s.Hit ((164:ℕ)*ε) 11 30 1 3 false :=
  (c30_13 s).hit e11_13 (by decide)

theorem h11_23 : s.Hit ((224:ℕ)*ε) 11 11 2 3 false :=
  (c11_23 s).hit e11_23 (by decide)

theorem h12_03 : s.Hit ((584:ℕ)*ε) 12 18 0 3 false :=
  (c18_03 s).hit e12_03 (by decide)

theorem h12_12 : s.Hit ((564:ℕ)*ε) 12 18 1 2 false :=
  (c18_12 s).hit e12_12 (by decide)

theorem h13_03 : s.Hit ((284:ℕ)*ε) 13 14 0 3 false :=
  (c14_03 s).hit e13_03 (by decide)

theorem h13_12 : s.Hit ((284:ℕ)*ε) 13 14 1 2 false :=
  (c14_12 s).hit e13_12 (by decide)

theorem h14_01 : s.Hit ((1644:ℕ)*ε) 14 6 0 1 false :=
  (c6_01 s).hit e14_01 (by decide)

theorem h14_23 : s.Hit ((3324:ℕ)*ε) 14 6 2 3 false :=
  (c6_23 s).hit e14_23 (by decide)

theorem h15_01 : s.Hit ((164:ℕ)*ε) 15 5 0 1 false :=
  (c5_01 s).hit e15_01 (by decide)

theorem h15_12 : s.Hit ((164:ℕ)*ε) 15 19 1 2 false :=
  (c19_12 s).hit e15_12 (by decide)

theorem h15_03 : s.Hit ((164:ℕ)*ε) 15 19 0 3 false :=
  (c19_03 s).hit e15_03 (by decide)

theorem h15_23 : s.Hit ((164:ℕ)*ε) 15 5 2 3 false :=
  (c5_23 s).hit e15_23 (by decide)

theorem h16_01 : s.Hit ((224:ℕ)*ε) 16 4 0 1 false :=
  (c4_01 s).hit e16_01 (by decide)

theorem h16_02 : s.Hit ((164:ℕ)*ε) 16 23 0 2 false :=
  (c23_02 s).hit e16_02 (by decide)

theorem h16_23 : s.Hit ((224:ℕ)*ε) 16 4 2 3 false :=
  (c4_23 s).hit e16_23 (by decide)

theorem h17_02 : s.Hit ((1004:ℕ)*ε) 17 22 0 2 false :=
  (c22_02 s).hit e17_02 (by decide)

theorem h17_13 : s.Hit ((484:ℕ)*ε) 17 22 1 3 false :=
  (c22_13 s).hit e17_13 (by decide)

theorem h18_12 : s.Hit ((224:ℕ)*ε) 18 20 1 2 false :=
  (c20_12 s).hit e18_12 (by decide)

theorem h18_03 : s.Hit ((224:ℕ)*ε) 18 20 0 3 false :=
  (c20_03 s).hit e18_03 (by decide)

theorem h18_23 : s.Hit ((164:ℕ)*ε) 18 12 2 3 false :=
  (c12_23 s).hit e18_23 (by decide)

theorem h19_13 : s.Hit ((364:ℕ)*ε) 19 23 1 3 false :=
  (c23_13 s).hit e19_13 (by decide)

theorem h19_02 : s.Hit ((164:ℕ)*ε) 19 21 0 2 false :=
  (c21_02 s).hit e19_02 (by decide)

theorem h20_02 : s.Hit ((164:ℕ)*ε) 20 21 0 2 false :=
  (c21_02 s).hit e20_02 (by decide)

theorem h20_12 : s.Hit ((164:ℕ)*ε) 20 13 1 2 false :=
  (c13_12 s).hit e20_12 (by decide)

theorem h20_03 : s.Hit ((164:ℕ)*ε) 20 13 0 3 false :=
  (c13_03 s).hit e20_03 (by decide)

theorem h20_13 : s.Hit ((164:ℕ)*ε) 20 21 1 3 false :=
  (c21_13 s).hit e20_13 (by decide)

theorem h21_01 : s.Hit ((1004:ℕ)*ε) 21 3 0 1 false :=
  (c3_01 s).hit e21_01 (by decide)

theorem h21_23 : s.Hit ((2044:ℕ)*ε) 21 3 2 3 false :=
  (c3_23 s).hit e21_23 (by decide)

theorem h22_12 : s.Hit ((164:ℕ)*ε) 22 19 1 2 false :=
  (c19_12 s).hit e22_12 (by decide)

theorem h22_02 : s.Hit ((604:ℕ)*ε) 22 27 0 2 false :=
  (c27_02 s).hit e22_02 (by decide)

theorem h22_03 : s.Hit ((164:ℕ)*ε) 22 19 0 3 false :=
  (c19_03 s).hit e22_03 (by decide)

theorem h22_13 : s.Hit ((224:ℕ)*ε) 22 28 1 3 false :=
  (c28_13 s).hit e22_13 (by decide)

theorem h23_23 : s.Hit ((164:ℕ)*ε) 23 5 2 3 false :=
  (c5_23 s).hit e23_23 (by decide)

theorem h23_02 : s.Hit ((164:ℕ)*ε) 23 26 0 2 false :=
  (c26_02 s).hit e23_02 (by decide)

theorem h23_01 : s.Hit ((164:ℕ)*ε) 23 5 0 1 false :=
  (c5_01 s).hit e23_01 (by decide)

theorem h23_13 : s.Hit ((484:ℕ)*ε) 23 27 1 3 false :=
  (c27_13 s).hit e23_13 (by decide)

theorem h24_23 : s.Hit ((164:ℕ)*ε) 24 5 2 3 false :=
  (c5_23 s).hit e24_23 (by decide)

theorem h24_02 : s.Hit ((224:ℕ)*ε) 24 28 0 2 false :=
  (c28_02 s).hit e24_02 (by decide)

theorem h24_01 : s.Hit ((164:ℕ)*ε) 24 5 0 1 false :=
  (c5_01 s).hit e24_01 (by decide)

theorem h24_13 : s.Hit ((484:ℕ)*ε) 24 22 1 3 false :=
  (c22_13 s).hit e24_13 (by decide)

theorem h25_23 : s.Hit ((3324:ℕ)*ε) 25 6 2 3 false :=
  (c6_23 s).hit e25_23 (by decide)

theorem h25_02 : s.Hit ((164:ℕ)*ε) 25 21 0 2 false :=
  (c21_02 s).hit e25_02 (by decide)

theorem h25_01 : s.Hit ((1644:ℕ)*ε) 25 6 0 1 false :=
  (c6_01 s).hit e25_01 (by decide)

theorem h25_13 : s.Hit ((164:ℕ)*ε) 25 21 1 3 false :=
  (c21_13 s).hit e25_13 (by decide)

theorem h26_23 : s.Hit ((224:ℕ)*ε) 26 9 2 3 false :=
  (c9_23 s).hit e26_23 (by decide)

theorem h26_13 : s.Hit ((164:ℕ)*ε) 26 26 1 3 false :=
  (c26_13 s).hit e26_13 (by decide)

theorem h26_01 : s.Hit ((224:ℕ)*ε) 26 9 0 1 false :=
  (c9_01 s).hit e26_01 (by decide)

theorem h26_02 : s.Hit ((164:ℕ)*ε) 26 25 0 2 false :=
  (c25_02 s).hit e26_02 (by decide)

theorem h27_12 : s.Hit ((284:ℕ)*ε) 27 14 1 2 false :=
  (c14_12 s).hit e27_12 (by decide)

theorem h27_13 : s.Hit ((224:ℕ)*ε) 27 28 1 3 false :=
  (c28_13 s).hit e27_13 (by decide)

theorem h27_03 : s.Hit ((284:ℕ)*ε) 27 14 0 3 false :=
  (c14_03 s).hit e27_03 (by decide)

theorem h27_02 : s.Hit ((604:ℕ)*ε) 27 27 0 2 false :=
  (c27_02 s).hit e27_02 (by decide)

theorem h28_12 : s.Hit ((164:ℕ)*ε) 28 15 1 2 false :=
  (c15_12 s).hit e28_12 (by decide)

theorem h28_01 : s.Hit ((224:ℕ)*ε) 28 7 0 1 false :=
  (c7_01 s).hit e28_01 (by decide)

theorem h28_03 : s.Hit ((164:ℕ)*ε) 28 15 0 3 false :=
  (c15_03 s).hit e28_03 (by decide)

theorem h28_23 : s.Hit ((224:ℕ)*ε) 28 7 2 3 false :=
  (c7_23 s).hit e28_23 (by decide)

theorem h29_12 : s.Hit ((164:ℕ)*ε) 29 13 1 2 false :=
  (c13_12 s).hit e29_12 (by decide)

theorem h29_13 : s.Hit ((364:ℕ)*ε) 29 23 1 3 false :=
  (c23_13 s).hit e29_13 (by decide)

theorem h29_03 : s.Hit ((164:ℕ)*ε) 29 13 0 3 false :=
  (c13_03 s).hit e29_03 (by decide)

theorem h29_02 : s.Hit ((224:ℕ)*ε) 29 28 0 2 false :=
  (c28_02 s).hit e29_02 (by decide)

theorem h30_13 : s.Hit ((224:ℕ)*ε) 30 28 1 3 false :=
  (c28_13 s).hit e30_13 (by decide)

theorem h30_23 : s.Hit ((364:ℕ)*ε) 30 8 2 3 false :=
  (c8_23 s).hit e30_23 (by decide)

theorem h30_02 : s.Hit ((224:ℕ)*ε) 30 28 0 2 false :=
  (c28_02 s).hit e30_02 (by decide)

theorem h30_01 : s.Hit ((1004:ℕ)*ε) 30 3 0 1 false :=
  (c3_01 s).hit e30_01 (by decide)

theorem h31_23 : s.Hit ((2044:ℕ)*ε) 31 3 2 3 false :=
  (c3_23 s).hit e31_23 (by decide)

theorem h31_12 : s.Hit ((164:ℕ)*ε) 31 13 1 2 false :=
  (c13_12 s).hit e31_12 (by decide)

theorem h31_01 : s.Hit ((1004:ℕ)*ε) 31 3 0 1 false :=
  (c3_01 s).hit e31_01 (by decide)

theorem h31_03 : s.Hit ((364:ℕ)*ε) 31 17 0 3 false :=
  (c17_03 s).hit e31_03 (by decide)

theorem h32_23 : s.Hit ((224:ℕ)*ε) 32 9 2 3 false :=
  (c9_23 s).hit e32_23 (by decide)

theorem h32_03 : s.Hit ((364:ℕ)*ε) 32 17 0 3 false :=
  (c17_03 s).hit e32_03 (by decide)

theorem h32_01 : s.Hit ((224:ℕ)*ε) 32 9 0 1 false :=
  (c9_01 s).hit e32_01 (by decide)

theorem h33_01 : s.Hit ((164:ℕ)*ε) 33 8 0 1 false :=
  (c8_01 s).hit e33_01 (by decide)

theorem h33_02 : s.Hit ((164:ℕ)*ε) 33 26 0 2 false :=
  (c26_02 s).hit e33_02 (by decide)

theorem h33_23 : s.Hit ((364:ℕ)*ε) 33 8 2 3 false :=
  (c8_23 s).hit e33_23 (by decide)

theorem h33_13 : s.Hit ((284:ℕ)*ε) 33 25 1 3 false :=
  (c25_13 s).hit e33_13 (by decide)

theorem h34_01 : s.Hit ((224:ℕ)*ε) 34 4 0 1 false :=
  (c4_01 s).hit e34_01 (by decide)

theorem h34_03 : s.Hit ((164:ℕ)*ε) 34 15 0 3 false :=
  (c15_03 s).hit e34_03 (by decide)

theorem h34_23 : s.Hit ((224:ℕ)*ε) 34 4 2 3 false :=
  (c4_23 s).hit e34_23 (by decide)

theorem h34_12 : s.Hit ((164:ℕ)*ε) 34 15 1 2 false :=
  (c15_12 s).hit e34_12 (by decide)

theorem h34_13 : s.Hit ((284:ℕ)*ε) 34 25 1 3 false :=
  (c25_13 s).hit e34_13 (by decide)

theorem h35_23 : s.Hit ((3324:ℕ)*ε) 35 6 2 3 false :=
  (c6_23 s).hit e35_23 (by decide)

theorem h35_02 : s.Hit ((604:ℕ)*ε) 35 27 0 2 false :=
  (c27_02 s).hit e35_02 (by decide)

theorem h35_01 : s.Hit ((1644:ℕ)*ε) 35 6 0 1 false :=
  (c6_01 s).hit e35_01 (by decide)

theorem h35_13 : s.Hit ((484:ℕ)*ε) 35 27 1 3 false :=
  (c27_13 s).hit e35_13 (by decide)

theorem h36_23 : s.Hit ((3324:ℕ)*ε) 36 6 2 3 false :=
  (c6_23 s).hit e36_23 (by decide)

theorem h36_02 : s.Hit ((164:ℕ)*ε) 36 26 0 2 false :=
  (c26_02 s).hit e36_02 (by decide)

theorem h36_01 : s.Hit ((1644:ℕ)*ε) 36 6 0 1 false :=
  (c6_01 s).hit e36_01 (by decide)

theorem h36_13 : s.Hit ((164:ℕ)*ε) 36 26 1 3 false :=
  (c26_13 s).hit e36_13 (by decide)

theorem h37_23 : s.Hit ((164:ℕ)*ε) 37 5 2 3 false :=
  (c5_23 s).hit e37_23 (by decide)

theorem h37_02 : s.Hit ((164:ℕ)*ε) 37 23 0 2 false :=
  (c23_02 s).hit e37_02 (by decide)

theorem h37_01 : s.Hit ((164:ℕ)*ε) 37 5 0 1 false :=
  (c5_01 s).hit e37_01 (by decide)

theorem h37_13 : s.Hit ((484:ℕ)*ε) 37 29 1 3 false :=
  (c29_13 s).hit e37_13 (by decide)

theorem h38_03 : s.Hit ((364:ℕ)*ε) 38 17 0 3 false :=
  (c17_03 s).hit e38_03 (by decide)

theorem h38_01 : s.Hit ((164:ℕ)*ε) 38 10 0 1 false :=
  (c10_01 s).hit e38_01 (by decide)

theorem h38_12 : s.Hit ((164:ℕ)*ε) 38 17 1 2 false :=
  (c17_12 s).hit e38_12 (by decide)

theorem h38_23 : s.Hit ((224:ℕ)*ε) 38 11 2 3 false :=
  (c11_23 s).hit e38_23 (by decide)

theorem h39_12 : s.Hit ((164:ℕ)*ε) 39 16 1 2 false :=
  (c16_12 s).hit e39_12 (by decide)

theorem h39_13 : s.Hit ((224:ℕ)*ε) 39 28 1 3 false :=
  (c28_13 s).hit e39_13 (by decide)

theorem h39_03 : s.Hit ((164:ℕ)*ε) 39 16 0 3 false :=
  (c16_03 s).hit e39_03 (by decide)

theorem h39_02 : s.Hit ((224:ℕ)*ε) 39 28 0 2 false :=
  (c28_02 s).hit e39_02 (by decide)

theorem h40_02 : s.Hit ((284:ℕ)*ε) 40 24 0 2 false :=
  (c24_02 s).hit e40_02 (by decide)

theorem h40_03 : s.Hit ((284:ℕ)*ε) 40 14 0 3 false :=
  (c14_03 s).hit e40_03 (by decide)

theorem h40_23 : s.Hit ((224:ℕ)*ε) 40 9 2 3 false :=
  (c9_23 s).hit e40_23 (by decide)

theorem h40_13 : s.Hit ((284:ℕ)*ε) 40 24 1 3 false :=
  (c24_13 s).hit e40_13 (by decide)

theorem h40_12 : s.Hit ((284:ℕ)*ε) 40 14 1 2 false :=
  (c14_12 s).hit e40_12 (by decide)

theorem h41_03 : s.Hit ((164:ℕ)*ε) 41 16 0 3 false :=
  (c16_03 s).hit e41_03 (by decide)

theorem h41_13 : s.Hit ((164:ℕ)*ε) 41 30 1 3 false :=
  (c30_13 s).hit e41_13 (by decide)

theorem h41_12 : s.Hit ((164:ℕ)*ε) 41 16 1 2 false :=
  (c16_12 s).hit e41_12 (by decide)

theorem h41_02 : s.Hit ((404:ℕ)*ε) 41 30 0 2 false :=
  (c30_02 s).hit e41_02 (by decide)

theorem h42_02 : s.Hit ((284:ℕ)*ε) 42 24 0 2 false :=
  (c24_02 s).hit e42_02 (by decide)

theorem h42_03 : s.Hit ((164:ℕ)*ε) 42 16 0 3 false :=
  (c16_03 s).hit e42_03 (by decide)

theorem h42_13 : s.Hit ((284:ℕ)*ε) 42 24 1 3 false :=
  (c24_13 s).hit e42_13 (by decide)

theorem h42_12 : s.Hit ((564:ℕ)*ε) 42 18 1 2 false :=
  (c18_12 s).hit e42_12 (by decide)

theorem h43_03 : s.Hit ((584:ℕ)*ε) 43 18 0 3 false :=
  (c18_03 s).hit e43_03 (by decide)

theorem h43_23 : s.Hit ((224:ℕ)*ε) 43 11 2 3 false :=
  (c11_23 s).hit e43_23 (by decide)

theorem h43_12 : s.Hit ((564:ℕ)*ε) 43 18 1 2 false :=
  (c18_12 s).hit e43_12 (by decide)

theorem h43_01 : s.Hit ((224:ℕ)*ε) 43 11 0 1 false :=
  (c11_01 s).hit e43_01 (by decide)

theorem h43_02 : s.Hit ((404:ℕ)*ε) 43 30 0 2 false :=
  (c30_02 s).hit e43_02 (by decide)

theorem h44_23 : s.Hit ((164:ℕ)*ε) 44 10 2 3 false :=
  (c10_23 s).hit e44_23 (by decide)

theorem h44_13 : s.Hit ((164:ℕ)*ε) 44 26 1 3 false :=
  (c26_13 s).hit e44_13 (by decide)

theorem h44_01 : s.Hit ((164:ℕ)*ε) 44 10 0 1 false :=
  (c10_01 s).hit e44_01 (by decide)

theorem h44_02 : s.Hit ((164:ℕ)*ε) 44 26 0 2 false :=
  (c26_02 s).hit e44_02 (by decide)

theorem h45_23 : s.Hit ((224:ℕ)*ε) 45 11 2 3 false :=
  (c11_23 s).hit e45_23 (by decide)

theorem h45_12 : s.Hit ((164:ℕ)*ε) 45 15 1 2 false :=
  (c15_12 s).hit e45_12 (by decide)

theorem h45_01 : s.Hit ((224:ℕ)*ε) 45 11 0 1 false :=
  (c11_01 s).hit e45_01 (by decide)

theorem h45_03 : s.Hit ((164:ℕ)*ε) 45 15 0 3 false :=
  (c15_03 s).hit e45_03 (by decide)

theorem h46_01 : s.Hit ((224:ℕ)*ε) 46 4 0 1 false :=
  (c4_01 s).hit e46_01 (by decide)

theorem h46_13 : s.Hit ((484:ℕ)*ε) 46 29 1 3 false :=
  (c29_13 s).hit e46_13 (by decide)

theorem h46_23 : s.Hit ((224:ℕ)*ε) 46 7 2 3 false :=
  (c7_23 s).hit e46_23 (by decide)

theorem h46_02 : s.Hit ((1124:ℕ)*ε) 46 29 0 2 false :=
  (c29_02 s).hit e46_02 (by decide)

theorem h47_02 : s.Hit ((1124:ℕ)*ε) 47 29 0 2 false :=
  (c29_02 s).hit e47_02 (by decide)

theorem h47_23 : s.Hit ((224:ℕ)*ε) 47 4 2 3 false :=
  (c4_23 s).hit e47_23 (by decide)

theorem h47_13 : s.Hit ((484:ℕ)*ε) 47 29 1 3 false :=
  (c29_13 s).hit e47_13 (by decide)

theorem h48_23 : s.Hit ((164:ℕ)*ε) 48 10 2 3 false :=
  (c10_23 s).hit e48_23 (by decide)

theorem h48_02 : s.Hit ((164:ℕ)*ε) 48 25 0 2 false :=
  (c25_02 s).hit e48_02 (by decide)

theorem h48_01 : s.Hit ((164:ℕ)*ε) 48 10 0 1 false :=
  (c10_01 s).hit e48_01 (by decide)

theorem h48_13 : s.Hit ((484:ℕ)*ε) 48 22 1 3 false :=
  (c22_13 s).hit e48_13 (by decide)

theorem h49_13 : s.Hit ((484:ℕ)*ε) 49 22 1 3 false :=
  (c22_13 s).hit e49_13 (by decide)

theorem h49_01 : s.Hit ((1644:ℕ)*ε) 49 6 0 1 false :=
  (c6_01 s).hit e49_01 (by decide)

theorem h49_02 : s.Hit ((1004:ℕ)*ε) 49 22 0 2 false :=
  (c22_02 s).hit e49_02 (by decide)

theorem h49_23 : s.Hit ((164:ℕ)*ε) 49 12 2 3 false :=
  (c12_23 s).hit e49_23 (by decide)

theorem h50_12 : s.Hit ((224:ℕ)*ε) 50 20 1 2 false :=
  (c20_12 s).hit e50_12 (by decide)

theorem h50_23 : s.Hit ((3324:ℕ)*ε) 50 6 2 3 false :=
  (c6_23 s).hit e50_23 (by decide)

theorem h50_03 : s.Hit ((224:ℕ)*ε) 50 20 0 3 false :=
  (c20_03 s).hit e50_03 (by decide)

theorem h50_01 : s.Hit ((1644:ℕ)*ε) 50 6 0 1 true :=
  (c6_01 s).hit e50_01 (by decide)

end
end MIPStar.Connes.Phase3Gap.FlowBraid
