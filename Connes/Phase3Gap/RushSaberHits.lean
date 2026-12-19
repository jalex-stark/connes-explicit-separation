import Connes.Phase3Gap.RushSaberPaths

/-! Same Saber table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.RushSaber
open Square Win Saber
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem h3_12 : s.Hit ((68:ℕ)*ε) 3 14 1 2 false :=
  Quick.hit (c14_12 s) e3_12 (by decide)

theorem h3_03 : s.Hit ((29:ℕ)*ε) 3 14 0 3 false :=
  Quick.hit (c14_03 s) e3_03 (by decide)

theorem h4_02 : s.Hit ((41:ℕ)*ε) 4 24 0 2 false :=
  Quick.hit (c24_02 s) e4_02 (by decide)

theorem h4_03 : s.Hit ((29:ℕ)*ε) 4 14 0 3 false :=
  Quick.hit (c14_03 s) e4_03 (by decide)

theorem h4_13 : s.Hit ((46:ℕ)*ε) 4 24 1 3 false :=
  Quick.hit (c24_13 s) e4_13 (by decide)

theorem h5_01 : s.Hit ((332:ℕ)*ε) 5 6 0 1 false :=
  Quick.hit (c6_01 s) e5_01 (by decide)

theorem h5_23 : s.Hit ((497:ℕ)*ε) 5 6 2 3 false :=
  Quick.hit (c6_23 s) e5_23 (by decide)

theorem h6_12 : s.Hit ((771:ℕ)*ε) 6 15 1 2 false :=
  Quick.hit (c15_12 s) e6_12 (by decide)

theorem h6_03 : s.Hit ((1105:ℕ)*ε) 6 15 0 3 false :=
  Quick.hit (c15_03 s) e6_03 (by decide)

theorem h7_02 : s.Hit ((100:ℕ)*ε) 7 23 0 2 false :=
  Quick.hit (c23_02 s) e7_02 (by decide)

theorem h7_13 : s.Hit ((105:ℕ)*ε) 7 23 1 3 false :=
  Quick.hit (c23_13 s) e7_13 (by decide)

theorem h8_01 : s.Hit ((29:ℕ)*ε) 8 7 0 1 false :=
  Quick.hit (c7_01 s) e8_01 (by decide)

theorem h8_03 : s.Hit ((29:ℕ)*ε) 8 13 0 3 false :=
  Quick.hit (c13_03 s) e8_03 (by decide)

theorem h8_12 : s.Hit ((34:ℕ)*ε) 8 13 1 2 false :=
  Quick.hit (c13_12 s) e8_12 (by decide)

theorem h9_01 : s.Hit ((29:ℕ)*ε) 9 5 0 1 false :=
  Quick.hit (c5_01 s) e9_01 (by decide)

theorem h9_13 : s.Hit ((34:ℕ)*ε) 9 21 1 3 false :=
  Quick.hit (c21_13 s) e9_13 (by decide)

theorem h9_02 : s.Hit ((29:ℕ)*ε) 9 21 0 2 false :=
  Quick.hit (c21_02 s) e9_02 (by decide)

theorem h9_23 : s.Hit ((34:ℕ)*ε) 9 5 2 3 false :=
  Quick.hit (c5_23 s) e9_23 (by decide)

theorem h10_02 : s.Hit ((29:ℕ)*ε) 10 25 0 2 false :=
  Quick.hit (c25_02 s) e10_02 (by decide)

theorem h10_03 : s.Hit ((41:ℕ)*ε) 10 16 0 3 false :=
  Quick.hit (c16_03 s) e10_03 (by decide)

theorem h10_12 : s.Hit ((46:ℕ)*ε) 10 16 1 2 false :=
  Quick.hit (c16_12 s) e10_12 (by decide)

theorem h11_12 : s.Hit ((505:ℕ)*ε) 11 17 1 2 false :=
  Quick.hit (c17_12 s) e11_12 (by decide)

theorem h11_03 : s.Hit ((500:ℕ)*ε) 11 17 0 3 false :=
  Quick.hit (c17_03 s) e11_03 (by decide)

theorem h12_01 : s.Hit ((29:ℕ)*ε) 12 8 0 1 false :=
  Quick.hit (c8_01 s) e12_01 (by decide)

theorem h12_03 : s.Hit ((29:ℕ)*ε) 12 12 0 3 false :=
  Quick.hit (c12_03 s) e12_03 (by decide)

theorem h12_12 : s.Hit ((34:ℕ)*ε) 12 12 1 2 false :=
  Quick.hit (c12_12 s) e12_12 (by decide)

theorem h12_23 : s.Hit ((34:ℕ)*ε) 12 8 2 3 false :=
  Quick.hit (c8_23 s) e12_23 (by decide)

theorem h13_01 : s.Hit ((29:ℕ)*ε) 13 9 0 1 false :=
  Quick.hit (c9_01 s) e13_01 (by decide)

theorem h13_03 : s.Hit ((29:ℕ)*ε) 13 11 0 3 false :=
  Quick.hit (c11_03 s) e13_03 (by decide)

theorem h13_12 : s.Hit ((34:ℕ)*ε) 13 11 1 2 false :=
  Quick.hit (c11_12 s) e13_12 (by decide)

theorem h13_23 : s.Hit ((34:ℕ)*ε) 13 9 2 3 false :=
  Quick.hit (c9_23 s) e13_23 (by decide)

theorem h14_02 : s.Hit ((65:ℕ)*ε) 14 27 0 2 false :=
  Quick.hit (c27_02 s) e14_02 (by decide)

theorem h14_13 : s.Hit ((70:ℕ)*ε) 14 20 1 3 false :=
  Quick.hit (c20_13 s) e14_13 (by decide)

theorem h15_02 : s.Hit ((100:ℕ)*ε) 15 28 0 2 false :=
  Quick.hit (c28_02 s) e15_02 (by decide)

theorem h15_13 : s.Hit ((169:ℕ)*ε) 15 28 1 3 false :=
  Quick.hit (c28_13 s) e15_13 (by decide)

theorem h16_03 : s.Hit ((352:ℕ)*ε) 16 10 0 3 false :=
  Quick.hit (c10_03 s) e16_03 (by decide)

theorem h16_12 : s.Hit ((238:ℕ)*ε) 16 10 1 2 false :=
  Quick.hit (c10_12 s) e16_12 (by decide)

theorem h17_01 : s.Hit ((41:ℕ)*ε) 17 3 0 1 false :=
  Quick.hit (c3_01 s) e17_01 (by decide)

theorem h17_02 : s.Hit ((29:ℕ)*ε) 17 19 0 2 false :=
  Quick.hit (c19_02 s) e17_02 (by decide)

theorem h17_23 : s.Hit ((46:ℕ)*ε) 17 3 2 3 false :=
  Quick.hit (c3_23 s) e17_23 (by decide)

theorem h18_02 : s.Hit ((29:ℕ)*ε) 18 19 0 2 false :=
  Quick.hit (c19_02 s) e18_02 (by decide)

theorem h18_13 : s.Hit ((68:ℕ)*ε) 18 19 1 3 false :=
  Quick.hit (c19_13 s) e18_13 (by decide)

theorem h19_12 : s.Hit ((236:ℕ)*ε) 19 18 1 2 false :=
  Quick.hit (c18_12 s) e19_12 (by decide)

theorem h19_03 : s.Hit ((148:ℕ)*ε) 19 18 0 3 false :=
  Quick.hit (c18_03 s) e19_03 (by decide)

theorem h20_02 : s.Hit ((41:ℕ)*ε) 20 22 0 2 false :=
  Quick.hit (c22_02 s) e20_02 (by decide)

theorem h20_12 : s.Hit ((34:ℕ)*ε) 20 13 1 2 false :=
  Quick.hit (c13_12 s) e20_12 (by decide)

theorem h20_03 : s.Hit ((29:ℕ)*ε) 20 13 0 3 false :=
  Quick.hit (c13_03 s) e20_03 (by decide)

theorem h20_13 : s.Hit ((46:ℕ)*ε) 20 22 1 3 false :=
  Quick.hit (c22_13 s) e20_13 (by decide)

theorem h21_01 : s.Hit ((107:ℕ)*ε) 21 4 0 1 false :=
  Quick.hit (c4_01 s) e21_01 (by decide)

theorem h21_02 : s.Hit ((98:ℕ)*ε) 21 20 0 2 false :=
  Quick.hit (c20_02 s) e21_02 (by decide)

theorem h22_23 : s.Hit ((34:ℕ)*ε) 22 9 2 3 false :=
  Quick.hit (c9_23 s) e22_23 (by decide)

theorem h22_13 : s.Hit ((105:ℕ)*ε) 22 23 1 3 false :=
  Quick.hit (c23_13 s) e22_13 (by decide)

theorem h22_01 : s.Hit ((29:ℕ)*ε) 22 9 0 1 false :=
  Quick.hit (c9_01 s) e22_01 (by decide)

theorem h22_02 : s.Hit ((41:ℕ)*ε) 22 24 0 2 false :=
  Quick.hit (c24_02 s) e22_02 (by decide)

theorem h23_12 : s.Hit ((34:ℕ)*ε) 23 11 1 2 false :=
  Quick.hit (c11_12 s) e23_12 (by decide)

theorem h23_13 : s.Hit ((46:ℕ)*ε) 23 22 1 3 false :=
  Quick.hit (c22_13 s) e23_13 (by decide)

theorem h23_03 : s.Hit ((29:ℕ)*ε) 23 11 0 3 false :=
  Quick.hit (c11_03 s) e23_03 (by decide)

theorem h23_02 : s.Hit ((100:ℕ)*ε) 23 23 0 2 false :=
  Quick.hit (c23_02 s) e23_02 (by decide)

theorem h24_03 : s.Hit ((29:ℕ)*ε) 24 11 0 3 false :=
  Quick.hit (c11_03 s) e24_03 (by decide)

theorem h24_13 : s.Hit ((46:ℕ)*ε) 24 24 1 3 false :=
  Quick.hit (c24_13 s) e24_13 (by decide)

theorem h24_12 : s.Hit ((34:ℕ)*ε) 24 11 1 2 false :=
  Quick.hit (c11_12 s) e24_12 (by decide)

theorem h24_02 : s.Hit ((100:ℕ)*ε) 24 28 0 2 false :=
  Quick.hit (c28_02 s) e24_02 (by decide)

theorem h25_23 : s.Hit ((34:ℕ)*ε) 25 8 2 3 false :=
  Quick.hit (c8_23 s) e25_23 (by decide)

theorem h25_13 : s.Hit ((68:ℕ)*ε) 25 19 1 3 false :=
  Quick.hit (c19_13 s) e25_13 (by decide)

theorem h25_01 : s.Hit ((29:ℕ)*ε) 25 8 0 1 false :=
  Quick.hit (c8_01 s) e25_01 (by decide)

theorem h25_02 : s.Hit ((29:ℕ)*ε) 25 19 0 2 false :=
  Quick.hit (c19_02 s) e25_02 (by decide)

theorem h26_23 : s.Hit ((497:ℕ)*ε) 26 6 2 3 false :=
  Quick.hit (c6_23 s) e26_23 (by decide)

theorem h26_02 : s.Hit ((41:ℕ)*ε) 26 22 0 2 false :=
  Quick.hit (c22_02 s) e26_02 (by decide)

theorem h26_01 : s.Hit ((332:ℕ)*ε) 26 6 0 1 false :=
  Quick.hit (c6_01 s) e26_01 (by decide)

theorem h26_13 : s.Hit ((332:ℕ)*ε) 26 27 1 3 false :=
  Quick.hit (c27_13 s) e26_13 (by decide)

theorem h27_12 : s.Hit ((505:ℕ)*ε) 27 17 1 2 false :=
  Quick.hit (c17_12 s) e27_12 (by decide)

theorem h27_02 : s.Hit ((100:ℕ)*ε) 27 23 0 2 false :=
  Quick.hit (c23_02 s) e27_02 (by decide)

theorem h27_03 : s.Hit ((500:ℕ)*ε) 27 17 0 3 false :=
  Quick.hit (c17_03 s) e27_03 (by decide)

theorem h27_13 : s.Hit ((46:ℕ)*ε) 27 24 1 3 false :=
  Quick.hit (c24_13 s) e27_13 (by decide)

theorem h28_03 : s.Hit ((29:ℕ)*ε) 28 13 0 3 false :=
  Quick.hit (c13_03 s) e28_03 (by decide)

theorem h28_13 : s.Hit ((169:ℕ)*ε) 28 28 1 3 false :=
  Quick.hit (c28_13 s) e28_13 (by decide)

theorem h28_12 : s.Hit ((34:ℕ)*ε) 28 13 1 2 false :=
  Quick.hit (c13_12 s) e28_12 (by decide)

theorem h28_02 : s.Hit ((100:ℕ)*ε) 28 28 0 2 false :=
  Quick.hit (c28_02 s) e28_02 (by decide)

theorem h29_23 : s.Hit ((46:ℕ)*ε) 29 3 2 3 false :=
  Quick.hit (c3_23 s) e29_23 (by decide)

theorem h29_13 : s.Hit ((68:ℕ)*ε) 29 19 1 3 false :=
  Quick.hit (c19_13 s) e29_13 (by decide)

theorem h29_01 : s.Hit ((41:ℕ)*ε) 29 3 0 1 false :=
  Quick.hit (c3_01 s) e29_01 (by decide)

theorem h29_02 : s.Hit ((41:ℕ)*ε) 29 24 0 2 false :=
  Quick.hit (c24_02 s) e29_02 (by decide)

theorem h30_13 : s.Hit ((46:ℕ)*ε) 30 24 1 3 false :=
  Quick.hit (c24_13 s) e30_13 (by decide)

theorem h30_12 : s.Hit ((68:ℕ)*ε) 30 14 1 2 false :=
  Quick.hit (c14_12 s) e30_12 (by decide)

theorem h30_02 : s.Hit ((41:ℕ)*ε) 30 24 0 2 false :=
  Quick.hit (c24_02 s) e30_02 (by decide)

theorem h30_03 : s.Hit ((148:ℕ)*ε) 30 18 0 3 false :=
  Quick.hit (c18_03 s) e30_03 (by decide)

theorem h31_12 : s.Hit ((236:ℕ)*ε) 31 18 1 2 false :=
  Quick.hit (c18_12 s) e31_12 (by decide)

theorem h31_23 : s.Hit ((46:ℕ)*ε) 31 3 2 3 false :=
  Quick.hit (c3_23 s) e31_23 (by decide)

theorem h31_03 : s.Hit ((148:ℕ)*ε) 31 18 0 3 false :=
  Quick.hit (c18_03 s) e31_03 (by decide)

theorem h31_01 : s.Hit ((332:ℕ)*ε) 31 6 0 1 false :=
  Quick.hit (c6_01 s) e31_01 (by decide)

theorem h32_02 : s.Hit ((41:ℕ)*ε) 32 24 0 2 false :=
  Quick.hit (c24_02 s) e32_02 (by decide)

theorem h32_01 : s.Hit ((29:ℕ)*ε) 32 7 0 1 false :=
  Quick.hit (c7_01 s) e32_01 (by decide)

theorem h32_13 : s.Hit ((46:ℕ)*ε) 32 24 1 3 false :=
  Quick.hit (c24_13 s) e32_13 (by decide)

theorem h32_23 : s.Hit ((54:ℕ)*ε) 32 7 2 3 false :=
  Quick.hit (c7_23 s) e32_23 (by decide)

theorem h33_02 : s.Hit ((65:ℕ)*ε) 33 27 0 2 false :=
  Quick.hit (c27_02 s) e33_02 (by decide)

theorem h33_03 : s.Hit ((29:ℕ)*ε) 33 13 0 3 false :=
  Quick.hit (c13_03 s) e33_03 (by decide)

theorem h33_13 : s.Hit ((70:ℕ)*ε) 33 20 1 3 false :=
  Quick.hit (c20_13 s) e33_13 (by decide)

theorem h33_12 : s.Hit ((34:ℕ)*ε) 33 13 1 2 false :=
  Quick.hit (c13_12 s) e33_12 (by decide)

theorem h33_23 : s.Hit ((54:ℕ)*ε) 33 7 2 3 false :=
  Quick.hit (c7_23 s) e33_23 (by decide)

theorem h34_23 : s.Hit ((34:ℕ)*ε) 34 8 2 3 false :=
  Quick.hit (c8_23 s) e34_23 (by decide)

theorem h34_13 : s.Hit ((105:ℕ)*ε) 34 23 1 3 false :=
  Quick.hit (c23_13 s) e34_13 (by decide)

theorem h34_01 : s.Hit ((29:ℕ)*ε) 34 8 0 1 false :=
  Quick.hit (c8_01 s) e34_01 (by decide)

theorem h34_02 : s.Hit ((100:ℕ)*ε) 34 23 0 2 false :=
  Quick.hit (c23_02 s) e34_02 (by decide)

theorem h35_12 : s.Hit ((34:ℕ)*ε) 35 12 1 2 false :=
  Quick.hit (c12_12 s) e35_12 (by decide)

theorem h35_13 : s.Hit ((46:ℕ)*ε) 35 22 1 3 false :=
  Quick.hit (c22_13 s) e35_13 (by decide)

theorem h35_03 : s.Hit ((29:ℕ)*ε) 35 12 0 3 false :=
  Quick.hit (c12_03 s) e35_03 (by decide)

theorem h35_02 : s.Hit ((41:ℕ)*ε) 35 22 0 2 false :=
  Quick.hit (c22_02 s) e35_02 (by decide)

theorem h36_23 : s.Hit ((34:ℕ)*ε) 36 9 2 3 false :=
  Quick.hit (c9_23 s) e36_23 (by decide)

theorem h36_13 : s.Hit ((70:ℕ)*ε) 36 20 1 3 false :=
  Quick.hit (c20_13 s) e36_13 (by decide)

theorem h36_01 : s.Hit ((29:ℕ)*ε) 36 9 0 1 false :=
  Quick.hit (c9_01 s) e36_01 (by decide)

theorem h36_02 : s.Hit ((98:ℕ)*ε) 36 20 0 2 false :=
  Quick.hit (c20_02 s) e36_02 (by decide)

theorem h37_03 : s.Hit ((500:ℕ)*ε) 37 17 0 3 false :=
  Quick.hit (c17_03 s) e37_03 (by decide)

theorem h37_02 : s.Hit ((29:ℕ)*ε) 37 25 0 2 false :=
  Quick.hit (c25_02 s) e37_02 (by decide)

theorem h37_12 : s.Hit ((505:ℕ)*ε) 37 17 1 2 false :=
  Quick.hit (c17_12 s) e37_12 (by decide)

theorem h37_13 : s.Hit ((34:ℕ)*ε) 37 21 1 3 false :=
  Quick.hit (c21_13 s) e37_13 (by decide)

theorem h38_13 : s.Hit ((34:ℕ)*ε) 38 21 1 3 false :=
  Quick.hit (c21_13 s) e38_13 (by decide)

theorem h38_03 : s.Hit ((29:ℕ)*ε) 38 14 0 3 false :=
  Quick.hit (c14_03 s) e38_03 (by decide)

theorem h38_02 : s.Hit ((29:ℕ)*ε) 38 21 0 2 false :=
  Quick.hit (c21_02 s) e38_02 (by decide)

theorem h38_12 : s.Hit ((68:ℕ)*ε) 38 14 1 2 false :=
  Quick.hit (c14_12 s) e38_12 (by decide)

theorem h39_03 : s.Hit ((500:ℕ)*ε) 39 17 0 3 false :=
  Quick.hit (c17_03 s) e39_03 (by decide)

theorem h39_02 : s.Hit ((500:ℕ)*ε) 39 26 0 2 false :=
  Quick.hit (c26_02 s) e39_02 (by decide)

theorem h39_23 : s.Hit ((497:ℕ)*ε) 39 6 2 3 false :=
  Quick.hit (c6_23 s) e39_23 (by decide)

theorem h39_12 : s.Hit ((505:ℕ)*ε) 39 17 1 2 false :=
  Quick.hit (c17_12 s) e39_12 (by decide)

theorem h39_13 : s.Hit ((505:ℕ)*ε) 39 26 1 3 false :=
  Quick.hit (c26_13 s) e39_13 (by decide)

theorem h40_12 : s.Hit ((771:ℕ)*ε) 40 15 1 2 false :=
  Quick.hit (c15_12 s) e40_12 (by decide)

theorem h40_02 : s.Hit ((29:ℕ)*ε) 40 21 0 2 false :=
  Quick.hit (c21_02 s) e40_02 (by decide)

theorem h40_03 : s.Hit ((1105:ℕ)*ε) 40 15 0 3 false :=
  Quick.hit (c15_03 s) e40_03 (by decide)

theorem h40_13 : s.Hit ((54:ℕ)*ε) 40 25 1 3 false :=
  Quick.hit (c25_13 s) e40_13 (by decide)

theorem h41_13 : s.Hit ((505:ℕ)*ε) 41 26 1 3 false :=
  Quick.hit (c26_13 s) e41_13 (by decide)

theorem h41_12 : s.Hit ((771:ℕ)*ε) 41 15 1 2 false :=
  Quick.hit (c15_12 s) e41_12 (by decide)

theorem h41_02 : s.Hit ((500:ℕ)*ε) 41 26 0 2 false :=
  Quick.hit (c26_02 s) e41_02 (by decide)

theorem h41_03 : s.Hit ((41:ℕ)*ε) 41 16 0 3 false :=
  Quick.hit (c16_03 s) e41_03 (by decide)

theorem h42_01 : s.Hit ((29:ℕ)*ε) 42 5 0 1 false :=
  Quick.hit (c5_01 s) e42_01 (by decide)

theorem h42_03 : s.Hit ((41:ℕ)*ε) 42 16 0 3 false :=
  Quick.hit (c16_03 s) e42_03 (by decide)

theorem h42_23 : s.Hit ((34:ℕ)*ε) 42 5 2 3 false :=
  Quick.hit (c5_23 s) e42_23 (by decide)

theorem h42_12 : s.Hit ((46:ℕ)*ε) 42 16 1 2 false :=
  Quick.hit (c16_12 s) e42_12 (by decide)

theorem h42_13 : s.Hit ((54:ℕ)*ε) 42 25 1 3 false :=
  Quick.hit (c25_13 s) e42_13 (by decide)

theorem h43_12 : s.Hit ((771:ℕ)*ε) 43 15 1 2 false :=
  Quick.hit (c15_12 s) e43_12 (by decide)

theorem h43_02 : s.Hit ((41:ℕ)*ε) 43 22 0 2 false :=
  Quick.hit (c22_02 s) e43_02 (by decide)

theorem h43_03 : s.Hit ((1105:ℕ)*ε) 43 15 0 3 false :=
  Quick.hit (c15_03 s) e43_03 (by decide)

theorem h43_13 : s.Hit ((46:ℕ)*ε) 43 22 1 3 false :=
  Quick.hit (c22_13 s) e43_13 (by decide)

theorem h44_02 : s.Hit ((29:ℕ)*ε) 44 21 0 2 false :=
  Quick.hit (c21_02 s) e44_02 (by decide)

theorem h44_03 : s.Hit ((29:ℕ)*ε) 44 13 0 3 false :=
  Quick.hit (c13_03 s) e44_03 (by decide)

theorem h44_13 : s.Hit ((34:ℕ)*ε) 44 21 1 3 false :=
  Quick.hit (c21_13 s) e44_13 (by decide)

theorem h44_12 : s.Hit ((34:ℕ)*ε) 44 13 1 2 false :=
  Quick.hit (c13_12 s) e44_12 (by decide)

theorem h45_02 : s.Hit ((65:ℕ)*ε) 45 27 0 2 false :=
  Quick.hit (c27_02 s) e45_02 (by decide)

theorem h45_01 : s.Hit ((107:ℕ)*ε) 45 4 0 1 false :=
  Quick.hit (c4_01 s) e45_01 (by decide)

theorem h45_13 : s.Hit ((332:ℕ)*ε) 45 27 1 3 false :=
  Quick.hit (c27_13 s) e45_13 (by decide)

theorem h45_23 : s.Hit ((217:ℕ)*ε) 45 4 2 3 false :=
  Quick.hit (c4_23 s) e45_23 (by decide)

theorem h46_23 : s.Hit ((217:ℕ)*ε) 46 4 2 3 false :=
  Quick.hit (c4_23 s) e46_23 (by decide)

theorem h46_13 : s.Hit ((70:ℕ)*ε) 46 20 1 3 false :=
  Quick.hit (c20_13 s) e46_13 (by decide)

theorem h46_01 : s.Hit ((107:ℕ)*ε) 46 4 0 1 false :=
  Quick.hit (c4_01 s) e46_01 (by decide)

theorem h47_03 : s.Hit ((1105:ℕ)*ε) 47 15 0 3 false :=
  Quick.hit (c15_03 s) e47_03 (by decide)

theorem h47_13 : s.Hit ((332:ℕ)*ε) 47 27 1 3 false :=
  Quick.hit (c27_13 s) e47_13 (by decide)

theorem h47_12 : s.Hit ((771:ℕ)*ε) 47 15 1 2 false :=
  Quick.hit (c15_12 s) e47_12 (by decide)

theorem h47_02 : s.Hit ((100:ℕ)*ε) 47 28 0 2 false :=
  Quick.hit (c28_02 s) e47_02 (by decide)

theorem h48_02 : s.Hit ((100:ℕ)*ε) 48 28 0 2 false :=
  Quick.hit (c28_02 s) e48_02 (by decide)

theorem h48_03 : s.Hit ((29:ℕ)*ε) 48 12 0 3 false :=
  Quick.hit (c12_03 s) e48_03 (by decide)

theorem h48_13 : s.Hit ((169:ℕ)*ε) 48 28 1 3 false :=
  Quick.hit (c28_13 s) e48_13 (by decide)

theorem h48_12 : s.Hit ((238:ℕ)*ε) 48 10 1 2 false :=
  Quick.hit (c10_12 s) e48_12 (by decide)

theorem h49_03 : s.Hit ((352:ℕ)*ε) 49 10 0 3 false :=
  Quick.hit (c10_03 s) e49_03 (by decide)

theorem h49_23 : s.Hit ((34:ℕ)*ε) 49 8 2 3 false :=
  Quick.hit (c8_23 s) e49_23 (by decide)

theorem h49_12 : s.Hit ((238:ℕ)*ε) 49 10 1 2 false :=
  Quick.hit (c10_12 s) e49_12 (by decide)

theorem h49_01 : s.Hit ((29:ℕ)*ε) 49 8 0 1 true :=
  Quick.hit (c8_01 s) e49_01 (by decide)

end
end MIPStar.Connes.Phase3Gap.RushSaber
