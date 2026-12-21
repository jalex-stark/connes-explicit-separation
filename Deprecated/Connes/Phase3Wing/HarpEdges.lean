import Deprecated.Connes.Phase3Wing.HarpTable

/-! Filled slots and orientations for the signed board. -/
namespace MIPStar.Connes.Phase3Wing.Harp

open Square Win
noncomputable section
theorem e3_03 : table.Edge 3 11 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e3_12 : table.Edge 3 15 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e3_01 : table.Edge 3 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e3_23 : table.Edge 3 0 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e4_01 : table.Edge 4 7 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e4_03 : table.Edge 4 11 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e4_23 : table.Edge 4 7 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e4_02 : table.Edge 4 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e4_13 : table.Edge 4 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e5_01 : table.Edge 5 8 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e5_23 : table.Edge 5 8 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e5_03 : table.Edge 5 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e5_12 : table.Edge 5 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e6_02 : table.Edge 6 29 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e6_13 : table.Edge 6 29 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e6_03 : table.Edge 6 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e6_12 : table.Edge 6 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e7_12 : table.Edge 7 14 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e7_03 : table.Edge 7 14 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e7_13 : table.Edge 7 31 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e7_23 : table.Edge 7 0 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e7_01 : table.Edge 7 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e8_13 : table.Edge 8 28 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e8_02 : table.Edge 8 28 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e8_12 : table.Edge 8 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e8_03 : table.Edge 8 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_02 : table.Edge 9 27 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e9_03 : table.Edge 9 17 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_13 : table.Edge 9 27 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_23 : table.Edge 9 0 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_01 : table.Edge 9 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e10_01 : table.Edge 10 6 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e10_13 : table.Edge 10 26 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e10_02 : table.Edge 10 26 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e10_23 : table.Edge 10 6 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e10_12 : table.Edge 10 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e10_03 : table.Edge 10 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e11_01 : table.Edge 11 6 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e11_12 : table.Edge 11 18 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e11_03 : table.Edge 11 18 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e11_23 : table.Edge 11 10 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e11_13 : table.Edge 11 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e11_02 : table.Edge 11 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e12_01 : table.Edge 12 5 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e12_13 : table.Edge 12 25 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e12_02 : table.Edge 12 25 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e12_23 : table.Edge 12 5 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e12_12 : table.Edge 12 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e12_03 : table.Edge 12 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e13_01 : table.Edge 13 4 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e13_13 : table.Edge 13 24 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e13_02 : table.Edge 13 24 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e13_12 : table.Edge 13 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e13_03 : table.Edge 13 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e14_01 : table.Edge 14 4 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e14_23 : table.Edge 14 4 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e14_13 : table.Edge 14 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e14_02 : table.Edge 14 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e15_03 : table.Edge 15 13 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e15_12 : table.Edge 15 13 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e15_02 : table.Edge 15 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e15_13 : table.Edge 15 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e16_02 : table.Edge 16 23 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e16_12 : table.Edge 16 13 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e16_13 : table.Edge 16 23 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e16_23 : table.Edge 16 0 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e16_01 : table.Edge 16 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e17_03 : table.Edge 17 12 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e17_12 : table.Edge 17 12 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e17_02 : table.Edge 17 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e17_13 : table.Edge 17 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e18_13 : table.Edge 18 22 1 3 true :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e18_02 : table.Edge 18 22 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e18_12 : table.Edge 18 1 1 2 true :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e18_03 : table.Edge 18 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e19_01 : table.Edge 19 9 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e19_23 : table.Edge 19 9 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e19_03 : table.Edge 19 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e19_12 : table.Edge 19 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e20_12 : table.Edge 20 19 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e20_03 : table.Edge 20 19 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e20_23 : table.Edge 20 9 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e20_13 : table.Edge 20 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e20_02 : table.Edge 20 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e21_12 : table.Edge 21 20 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e21_03 : table.Edge 21 20 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e21_13 : table.Edge 21 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e21_02 : table.Edge 21 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e22_01 : table.Edge 22 3 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e22_12 : table.Edge 22 21 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e22_03 : table.Edge 22 21 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e22_23 : table.Edge 22 3 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e22_13 : table.Edge 22 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e22_02 : table.Edge 22 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e23_02 : table.Edge 23 28 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e23_03 : table.Edge 23 16 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e23_23 : table.Edge 23 0 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e23_12 : table.Edge 23 16 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e23_13 : table.Edge 23 28 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e24_13 : table.Edge 24 24 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e24_03 : table.Edge 24 14 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e24_02 : table.Edge 24 24 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e24_12 : table.Edge 24 15 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e25_23 : table.Edge 25 4 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e25_02 : table.Edge 25 28 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e25_01 : table.Edge 25 4 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e25_13 : table.Edge 25 31 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e26_02 : table.Edge 26 24 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e26_03 : table.Edge 26 11 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e26_13 : table.Edge 26 24 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e26_12 : table.Edge 26 12 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e27_13 : table.Edge 27 25 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e27_03 : table.Edge 27 19 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e27_02 : table.Edge 27 25 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e27_12 : table.Edge 27 19 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e28_01 : table.Edge 28 8 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e28_12 : table.Edge 28 16 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e28_23 : table.Edge 28 8 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e28_03 : table.Edge 28 15 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e29_23 : table.Edge 29 6 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e29_03 : table.Edge 29 14 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e29_01 : table.Edge 29 6 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e29_12 : table.Edge 29 15 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e30_02 : table.Edge 30 28 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e30_03 : table.Edge 30 12 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e30_13 : table.Edge 30 28 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e30_12 : table.Edge 30 12 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e31_03 : table.Edge 31 19 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e31_01 : table.Edge 31 9 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e31_12 : table.Edge 31 19 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e31_23 : table.Edge 31 7 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e32_23 : table.Edge 32 7 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e32_12 : table.Edge 32 15 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e32_01 : table.Edge 32 7 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e32_03 : table.Edge 32 20 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e33_03 : table.Edge 33 20 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e33_01 : table.Edge 33 9 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e33_12 : table.Edge 33 20 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e33_23 : table.Edge 33 8 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e34_02 : table.Edge 34 26 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e34_01 : table.Edge 34 8 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e34_13 : table.Edge 34 26 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e34_23 : table.Edge 34 8 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e35_02 : table.Edge 35 28 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e35_03 : table.Edge 35 11 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e35_13 : table.Edge 35 28 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e35_12 : table.Edge 35 11 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e36_23 : table.Edge 36 7 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e36_13 : table.Edge 36 23 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e36_01 : table.Edge 36 7 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e36_02 : table.Edge 36 23 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e36_12 : table.Edge 36 11 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e37_23 : table.Edge 37 5 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e37_03 : table.Edge 37 14 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e37_01 : table.Edge 37 5 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e37_12 : table.Edge 37 14 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e38_13 : table.Edge 38 25 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e38_03 : table.Edge 38 16 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e38_02 : table.Edge 38 25 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e38_12 : table.Edge 38 16 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e39_23 : table.Edge 39 4 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e39_02 : table.Edge 39 23 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e39_01 : table.Edge 39 4 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e39_13 : table.Edge 39 30 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e40_23 : table.Edge 40 6 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e40_03 : table.Edge 40 17 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e40_01 : table.Edge 40 6 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e40_12 : table.Edge 40 17 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e41_02 : table.Edge 41 27 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e41_01 : table.Edge 41 7 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e41_13 : table.Edge 41 27 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e41_23 : table.Edge 41 7 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e42_03 : table.Edge 42 18 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e42_01 : table.Edge 42 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e42_12 : table.Edge 42 18 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e42_23 : table.Edge 42 8 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e43_13 : table.Edge 43 29 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e43_12 : table.Edge 43 17 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e43_02 : table.Edge 43 29 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e43_03 : table.Edge 43 21 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e44_01 : table.Edge 44 6 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e44_02 : table.Edge 44 29 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e44_23 : table.Edge 44 10 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e44_13 : table.Edge 44 27 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e45_02 : table.Edge 45 27 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e45_01 : table.Edge 45 3 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e45_13 : table.Edge 45 27 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e45_23 : table.Edge 45 3 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e45_12 : table.Edge 45 17 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e46_13 : table.Edge 46 29 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e46_12 : table.Edge 46 16 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e46_02 : table.Edge 46 29 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e46_03 : table.Edge 46 16 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e47_12 : table.Edge 47 21 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e47_02 : table.Edge 47 28 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e47_03 : table.Edge 47 21 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e47_13 : table.Edge 47 28 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e48_03 : table.Edge 48 13 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e48_13 : table.Edge 48 30 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e48_12 : table.Edge 48 13 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e48_02 : table.Edge 48 30 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e49_02 : table.Edge 49 30 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e49_12 : table.Edge 49 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e49_13 : table.Edge 49 30 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e49_03 : table.Edge 49 15 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e50_02 : table.Edge 50 29 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e50_03 : table.Edge 50 15 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e50_13 : table.Edge 50 29 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e50_12 : table.Edge 50 12 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e51_12 : table.Edge 51 12 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e51_13 : table.Edge 51 25 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e51_03 : table.Edge 51 12 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e51_02 : table.Edge 51 22 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e52_02 : table.Edge 52 22 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e52_01 : table.Edge 52 5 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e52_13 : table.Edge 52 22 1 3 true :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e52_23 : table.Edge 52 5 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

end
end MIPStar.Connes.Phase3Wing.Harp
