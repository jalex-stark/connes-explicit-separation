import Connes.Phase3Small.Twig
import Connes.Phase3Gap.Lane
import Connes.Phase3Gap.LaneStart

/-! Directional estimates on the board with three incomplete rows. -/
namespace MIPStar.Connes.Phase3Small.Sail
open Square Win Phase3Gap
open Twig (page)
noncomputable section
set_option maxRecDepth 16384

theorem e11_01 : page.Edge 11 11 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e11_03 : page.Edge 11 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e11_12 : page.Edge 11 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e11_13 : page.Edge 11 30 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e11_23 : page.Edge 11 11 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e12_01 : page.Edge 12 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e12_03 : page.Edge 12 18 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e12_12 : page.Edge 12 18 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e12_23 : page.Edge 12 0 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e33_01 : page.Edge 33 8 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e33_23 : page.Edge 33 8 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e34_03 : page.Edge 34 15 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e34_12 : page.Edge 34 15 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e3_01 : page.Edge 3 8 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e3_02 : page.Edge 3 28 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e3_03 : page.Edge 3 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e3_12 : page.Edge 3 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e3_13 : page.Edge 3 28 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e40_01 : page.Edge 40 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e40_02 : page.Edge 40 24 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e40_03 : page.Edge 40 14 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e40_13 : page.Edge 40 24 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e40_23 : page.Edge 40 9 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e41_02 : page.Edge 41 30 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e41_03 : page.Edge 41 16 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e41_12 : page.Edge 41 16 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e41_13 : page.Edge 41 30 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e42_02 : page.Edge 42 24 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e42_03 : page.Edge 42 16 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e42_12 : page.Edge 42 18 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e42_13 : page.Edge 42 24 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e43_03 : page.Edge 43 18 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e43_12 : page.Edge 43 18 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e4_01 : page.Edge 4 8 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e4_02 : page.Edge 4 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e4_13 : page.Edge 4 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e4_23 : page.Edge 4 8 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e5_01 : page.Edge 5 9 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e5_02 : page.Edge 5 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e5_12 : page.Edge 5 17 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e5_13 : page.Edge 5 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e5_23 : page.Edge 5 9 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e7_01 : page.Edge 7 10 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e7_02 : page.Edge 7 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e7_03 : page.Edge 7 16 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e7_12 : page.Edge 7 16 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e7_13 : page.Edge 7 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e7_23 : page.Edge 7 10 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_01 : page.Edge 9 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e9_02 : page.Edge 9 26 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e9_03 : page.Edge 9 15 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_12 : page.Edge 9 15 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e9_13 : page.Edge 9 26 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_23 : page.Edge 9 0 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt page T ε)

theorem d8_01 : Lane.Dir s 28 8 0 1 :=
  Lane.via (by decide) e3_01 e3_13.flip
    (Lane.known (Lane.first s 1 0 3) e3_03)

theorem d8_10 : Lane.Dir s 28 8 1 0 :=
  Lane.via (by decide) e3_01.flip e3_02.flip
    (Lane.known (Lane.first s 1 1 2) e3_12)

theorem d8_23 : Lane.Dir s 61 8 2 3 :=
  Lane.via (by decide) e4_23 e4_13
    (Lane.link (Lane.known (Lane.first s 2 2 0) e4_02.flip) (Lane.go (d8_01 s) e4_01))

theorem d8_32 : Lane.Dir s 61 8 3 2 :=
  Lane.via (by decide) e4_23.flip e4_02
    (Lane.link (Lane.known (Lane.first s 2 3 1) e4_13.flip) (Lane.go (d8_10 s) e4_01.flip))

theorem d26_02 : Lane.Dir s 28 26 0 2 :=
  Lane.via (by decide) e9_02 e9_12
    (Lane.known (Lane.first s 0 0 1) e9_01)

theorem d26_20 : Lane.Dir s 28 26 2 0 :=
  Lane.via (by decide) e9_02.flip e9_03.flip
    (Lane.known (Lane.first s 0 2 3) e9_23)

theorem d15_03 : Lane.Dir s 28 15 0 3 :=
  Lane.via (by decide) e9_03 e9_13
    (Lane.known (Lane.first s 0 0 1) e9_01)

theorem d15_30 : Lane.Dir s 28 15 3 0 :=
  Lane.via (by decide) e9_03.flip e9_02.flip
    (Lane.known (Lane.first s 0 3 2) e9_23.flip)

theorem d15_12 : Lane.Dir s 28 15 1 2 :=
  Lane.via (by decide) e9_12 e9_02
    (Lane.known (Lane.first s 0 1 0) e9_01.flip)

theorem d15_21 : Lane.Dir s 28 15 2 1 :=
  Lane.via (by decide) e9_12.flip e9_13.flip
    (Lane.known (Lane.first s 0 2 3) e9_23)

theorem d24_13 : Lane.Dir s 28 24 1 3 :=
  Lane.via (by decide) e40_13 e40_03
    (Lane.known (Lane.first s 0 1 0) e40_01.flip)

theorem d16_30 : Lane.Dir s 28 16 3 0 :=
  Lane.via (by decide) e7_03.flip e7_01.flip
    (Lane.known (Lane.first s 2 3 1) e7_13.flip)

theorem d18_12 : Lane.Dir s 76 18 1 2 :=
  Lane.via (by decide) e42_12 e42_02
    (Lane.link (Lane.go (d24_13 s) e42_13) (Lane.go (d16_30 s) e42_03.flip))

theorem d18_03 : Lane.Dir s 109 18 0 3 :=
  Lane.via (by decide) e12_03 e12_23
    (Lane.link (Lane.known (Lane.first s 0 0 1) e12_01) (Lane.go (d18_12 s) e12_12))

theorem d17_21 : Lane.Dir s 28 17 2 1 :=
  Lane.via (by decide) e5_12.flip e5_01
    (Lane.known (Lane.first s 2 2 0) e5_02.flip)

theorem d9_23 : Lane.Dir s 43 9 2 3 :=
  Lane.via (by decide) e5_23 e5_13
    (Lane.go (d17_21 s) e5_12.flip)

theorem d24_20 : Lane.Dir s 58 24 2 0 :=
  Lane.via (by decide) e40_02.flip e40_03.flip
    (Lane.go (d9_23 s) e40_23)

theorem d16_03 : Lane.Dir s 28 16 0 3 :=
  Lane.via (by decide) e7_03 e7_23
    (Lane.known (Lane.first s 2 0 2) e7_02)

theorem d18_21 : Lane.Dir s 106 18 2 1 :=
  Lane.via (by decide) e42_12.flip e42_13.flip
    (Lane.link (Lane.go (d24_20 s) e42_02.flip) (Lane.go (d16_03 s) e42_03))

theorem d18_30 : Lane.Dir s 139 18 3 0 :=
  Lane.via (by decide) e12_03.flip e12_01.flip
    (Lane.link (Lane.known (Lane.first s 0 3 2) e12_23.flip) (Lane.go (d18_21 s) e12_12.flip))

theorem d30_31 : Lane.Dir s 28 30 3 1 :=
  Lane.via (by decide) e11_13.flip e11_01
    (Lane.known (Lane.first s 1 3 0) e11_03.flip)

theorem d30_02 : Lane.Dir s 76 30 0 2 :=
  Lane.via (by decide) e41_02 e41_12
    (Lane.link (Lane.go (d16_03 s) e41_03) (Lane.go (d30_31 s) e41_13.flip))

theorem d16_21 : Lane.Dir s 28 16 2 1 :=
  Lane.via (by decide) e7_12.flip e7_01
    (Lane.known (Lane.first s 2 2 0) e7_02.flip)

theorem d30_13 : Lane.Dir s 28 30 1 3 :=
  Lane.via (by decide) e11_13 e11_23
    (Lane.known (Lane.first s 1 1 2) e11_12)

theorem d30_20 : Lane.Dir s 76 30 2 0 :=
  Lane.via (by decide) e41_02.flip e41_03.flip
    (Lane.link (Lane.go (d16_21 s) e41_12.flip) (Lane.go (d30_13 s) e41_13))

theorem c8_01 : s.Cross 23 8 0 1 :=
  Lane.cross (d8_01 s) (d8_10 s) (by decide) (by decide)

theorem c8_23 : s.Cross 46 8 2 3 :=
  Lane.cross (d8_23 s) (d8_32 s) (by decide) (by decide)

theorem c26_02 : s.Cross 23 26 0 2 :=
  Lane.cross (d26_02 s) (d26_20 s) (by decide) (by decide)

theorem c15_03 : s.Cross 23 15 0 3 :=
  Lane.cross (d15_03 s) (d15_30 s) (by decide) (by decide)

theorem c15_12 : s.Cross 23 15 1 2 :=
  Lane.cross (d15_12 s) (d15_21 s) (by decide) (by decide)

theorem c18_03 : s.Cross 91 18 0 3 :=
  Lane.cross (d18_03 s) (d18_30 s) (by decide) (by decide)

theorem c18_12 : s.Cross 68 18 1 2 :=
  Lane.cross (d18_12 s) (d18_21 s) (by decide) (by decide)

theorem c30_02 : s.Cross 57 30 0 2 :=
  Lane.cross (d30_02 s) (d30_20 s) (by decide) (by decide)

#print axioms c8_01
#print axioms c8_23
#print axioms c26_02
#print axioms c15_03
#print axioms c15_12
#print axioms c18_03
#print axioms c18_12
#print axioms c30_02
end
end MIPStar.Connes.Phase3Small.Sail
