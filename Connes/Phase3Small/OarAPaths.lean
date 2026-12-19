import Connes.Phase3Small.Oar
import Connes.Phase3Gap.Lane
import Connes.Phase3Gap.LaneStart

namespace MIPStar.Connes.Phase3Small.OarA
open Square Win Phase3Gap Crew Oar
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt (page first) T ε)

theorem e10_01 : (page first).Edge 10 7 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e10_02 : (page first).Edge 10 25 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e10_03 : (page first).Edge 10 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e10_12 : (page first).Edge 10 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e10_23 : (page first).Edge 10 7 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e11_01 : (page first).Edge 11 11 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e11_03 : (page first).Edge 11 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e11_12 : (page first).Edge 11 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e11_13 : (page first).Edge 11 30 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e11_23 : (page first).Edge 11 11 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e20_01 : (page first).Edge 20 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e20_02 : (page first).Edge 20 21 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e20_12 : (page first).Edge 20 13 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e20_13 : (page first).Edge 20 21 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e20_23 : (page first).Edge 20 0 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e21_01 : (page first).Edge 21 3 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e21_02 : (page first).Edge 21 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e21_13 : (page first).Edge 21 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e21_23 : (page first).Edge 21 3 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e26_02 : (page first).Edge 26 25 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e26_13 : (page first).Edge 26 26 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e30_01 : (page first).Edge 30 3 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e30_02 : (page first).Edge 30 28 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e30_13 : (page first).Edge 30 28 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e30_23 : (page first).Edge 30 8 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e31_01 : (page first).Edge 31 3 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e31_03 : (page first).Edge 31 17 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e31_12 : (page first).Edge 31 13 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e31_23 : (page first).Edge 31 3 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e32_03 : (page first).Edge 32 17 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e32_12 : (page first).Edge 32 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e33_01 : (page first).Edge 33 8 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e33_23 : (page first).Edge 33 8 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e36_02 : (page first).Edge 36 26 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e36_13 : (page first).Edge 36 26 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e38_01 : (page first).Edge 38 10 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e38_03 : (page first).Edge 38 17 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e38_12 : (page first).Edge 38 17 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e38_23 : (page first).Edge 38 11 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e39_02 : (page first).Edge 39 28 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e39_13 : (page first).Edge 39 28 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e3_01 : (page first).Edge 3 8 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e3_02 : (page first).Edge 3 28 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e3_03 : (page first).Edge 3 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e3_12 : (page first).Edge 3 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e3_13 : (page first).Edge 3 28 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e44_01 : (page first).Edge 44 10 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e44_02 : (page first).Edge 44 26 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e44_13 : (page first).Edge 44 26 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e44_23 : (page first).Edge 44 10 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e4_01 : (page first).Edge 4 8 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e4_02 : (page first).Edge 4 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e4_13 : (page first).Edge 4 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e4_23 : (page first).Edge 4 8 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e5_02 : (page first).Edge 5 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e5_13 : (page first).Edge 5 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e6_01 : (page first).Edge 6 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e6_03 : (page first).Edge 6 17 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e6_12 : (page first).Edge 6 17 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e6_23 : (page first).Edge 6 0 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e7_01 : (page first).Edge 7 10 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e7_23 : (page first).Edge 7 10 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_01 : (page first).Edge 9 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e9_02 : (page first).Edge 9 26 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e9_03 : (page first).Edge 9 15 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_12 : (page first).Edge 9 15 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e9_13 : (page first).Edge 9 26 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_23 : (page first).Edge 9 0 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem d8_01 : Lane.Dir s 28 8 0 1 :=
  Lane.via (by decide) e3_01 e3_13.flip
    (Lane.known (Lane.first s 1 0 3) e3_03)

theorem d28_02 : Lane.Dir s 43 28 0 2 :=
  Lane.via (by decide) e3_02 e3_12
    (Lane.go (d8_01 s) e3_01)

theorem d8_23 : Lane.Dir s 61 8 2 3 :=
  Lane.via (by decide) e4_23 e4_13
    (Lane.link (Lane.known (Lane.first s 2 2 0) e4_02.flip) (Lane.go (d8_01 s) e4_01))

theorem d3_01 : Lane.Dir s 124 3 0 1 :=
  Lane.via (by decide) e30_01 e30_13.flip
    (Lane.link (Lane.go (d28_02 s) e30_02) (Lane.go (d8_23 s) e30_23))

theorem d13_12 : Lane.Dir s 28 13 1 2 :=
  Lane.via (by decide) e20_12 e20_02
    (Lane.known (Lane.first s 0 1 0) e20_01.flip)

theorem d17_03 : Lane.Dir s 172 17 0 3 :=
  Lane.via (by decide) e31_03 e31_23
    (Lane.link (Lane.go (d3_01 s) e31_01) (Lane.go (d13_12 s) e31_12))

theorem d30_31 : Lane.Dir s 28 30 3 1 :=
  Lane.via (by decide) e11_13.flip e11_01
    (Lane.known (Lane.first s 1 3 0) e11_03.flip)

theorem d11_32 : Lane.Dir s 43 11 3 2 :=
  Lane.via (by decide) e11_23.flip e11_12
    (Lane.go (d30_31 s) e11_13.flip)

theorem d10_01 : Lane.Dir s 235 10 0 1 :=
  Lane.via (by decide) e38_01 e38_12.flip
    (Lane.link (Lane.go (d17_03 s) e38_03) (Lane.go (d11_32 s) e38_23.flip))

theorem d17_12 : Lane.Dir s 205 17 1 2 :=
  Lane.via (by decide) e6_12 e6_23.flip
    (Lane.link (Lane.known (Lane.first s 0 1 0) e6_01.flip) (Lane.go (d17_03 s) e6_03))

theorem d11_23 : Lane.Dir s 28 11 2 3 :=
  Lane.via (by decide) e11_23 e11_13
    (Lane.known (Lane.first s 1 2 1) e11_12.flip)

theorem d10_10 : Lane.Dir s 253 10 1 0 :=
  Lane.via (by decide) e38_01.flip e38_03.flip
    (Lane.link (Lane.go (d17_12 s) e38_12) (Lane.go (d11_23 s) e38_23))

theorem d26_20 : Lane.Dir s 28 26 2 0 :=
  Lane.via (by decide) e9_02.flip e9_03.flip
    (Lane.known (Lane.first s 0 2 3) e9_23)

theorem d10_23 : Lane.Dir s 283 10 2 3 :=
  Lane.via (by decide) e44_23 e44_13
    (Lane.link (Lane.go (d26_20 s) e44_02.flip) (Lane.go (d10_01 s) e44_01))

theorem d26_31 : Lane.Dir s 28 26 3 1 :=
  Lane.via (by decide) e9_13.flip e9_12.flip
    (Lane.known (Lane.first s 0 3 2) e9_23.flip)

theorem d10_32 : Lane.Dir s 301 10 3 2 :=
  Lane.via (by decide) e44_23.flip e44_02
    (Lane.link (Lane.go (d26_31 s) e44_13.flip) (Lane.go (d10_10 s) e44_01.flip))

theorem d8_10 : Lane.Dir s 28 8 1 0 :=
  Lane.via (by decide) e3_01.flip e3_02.flip
    (Lane.known (Lane.first s 1 1 2) e3_12)

theorem d8_32 : Lane.Dir s 61 8 3 2 :=
  Lane.via (by decide) e4_23.flip e4_02
    (Lane.link (Lane.known (Lane.first s 2 3 1) e4_13.flip) (Lane.go (d8_10 s) e4_01.flip))

theorem d28_20 : Lane.Dir s 28 28 2 0 :=
  Lane.via (by decide) e3_02.flip e3_01.flip
    (Lane.known (Lane.first s 1 2 1) e3_12.flip)

theorem d28_13 : Lane.Dir s 43 28 1 3 :=
  Lane.via (by decide) e3_13 e3_03
    (Lane.go (d8_10 s) e3_01.flip)

theorem d28_31 : Lane.Dir s 28 28 3 1 :=
  Lane.via (by decide) e3_13.flip e3_01
    (Lane.known (Lane.first s 1 3 0) e3_03.flip)

theorem d3_10 : Lane.Dir s 124 3 1 0 :=
  Lane.via (by decide) e30_01.flip e30_02.flip
    (Lane.link (Lane.go (d28_13 s) e30_13) (Lane.go (d8_32 s) e30_23.flip))

theorem d3_32 : Lane.Dir s 157 3 3 2 :=
  Lane.via (by decide) e21_23.flip e21_02
    (Lane.link (Lane.known (Lane.first s 2 3 1) e21_13.flip) (Lane.go (d3_10 s) e21_01.flip))

theorem d13_21 : Lane.Dir s 28 13 2 1 :=
  Lane.via (by decide) e20_12.flip e20_13.flip
    (Lane.known (Lane.first s 0 2 3) e20_23)

theorem d17_30 : Lane.Dir s 205 17 3 0 :=
  Lane.via (by decide) e31_03.flip e31_01.flip
    (Lane.link (Lane.go (d3_32 s) e31_23.flip) (Lane.go (d13_21 s) e31_12.flip))

theorem d17_21 : Lane.Dir s 238 17 2 1 :=
  Lane.via (by decide) e6_12.flip e6_01
    (Lane.link (Lane.known (Lane.first s 0 2 3) e6_23) (Lane.go (d17_30 s) e6_03.flip))

theorem d26_02 : Lane.Dir s 28 26 0 2 :=
  Lane.via (by decide) e9_02 e9_12
    (Lane.known (Lane.first s 0 0 1) e9_01)

theorem d26_13 : Lane.Dir s 28 26 1 3 :=
  Lane.via (by decide) e9_13 e9_03
    (Lane.known (Lane.first s 0 1 0) e9_01.flip)

theorem d25_02 : Lane.Dir s 28 25 0 2 :=
  Lane.via (by decide) e10_02 e10_23.flip
    (Lane.known (Lane.first s 1 0 3) e10_03)

theorem d25_20 : Lane.Dir s 28 25 2 0 :=
  Lane.via (by decide) e10_02.flip e10_01.flip
    (Lane.known (Lane.first s 1 2 1) e10_12.flip)

theorem c10_01 : s.Cross 176 10 0 1 :=
  Lane.cross (d10_01 s) (d10_10 s) (by decide) (by decide)

theorem c10_23 : s.Cross 210 10 2 3 :=
  Lane.cross (d10_23 s) (d10_32 s) (by decide) (by decide)

theorem c8_01 : s.Cross 23 8 0 1 :=
  Lane.cross (d8_01 s) (d8_10 s) (by decide) (by decide)

theorem c8_23 : s.Cross 46 8 2 3 :=
  Lane.cross (d8_23 s) (d8_32 s) (by decide) (by decide)

theorem c28_02 : s.Cross 29 28 0 2 :=
  Lane.cross (d28_02 s) (d28_20 s) (by decide) (by decide)

theorem c28_13 : s.Cross 29 28 1 3 :=
  Lane.cross (d28_13 s) (d28_31 s) (by decide) (by decide)

theorem c17_12 : s.Cross 160 17 1 2 :=
  Lane.cross (d17_12 s) (d17_21 s) (by decide) (by decide)

theorem c26_02 : s.Cross 23 26 0 2 :=
  Lane.cross (d26_02 s) (d26_20 s) (by decide) (by decide)

theorem c26_13 : s.Cross 23 26 1 3 :=
  Lane.cross (d26_13 s) (d26_31 s) (by decide) (by decide)

theorem c25_02 : s.Cross 23 25 0 2 :=
  Lane.cross (d25_02 s) (d25_20 s) (by decide) (by decide)

theorem c17_03 : s.Cross 137 17 0 3 :=
  Lane.cross (d17_03 s) (d17_30 s) (by decide) (by decide)

#print axioms c10_01
#print axioms c10_23
#print axioms c8_01
#print axioms c8_23
#print axioms c28_02
#print axioms c28_13
#print axioms c17_12
#print axioms c26_02
#print axioms c26_13
#print axioms c25_02
#print axioms c17_03
end
end MIPStar.Connes.Phase3Small.OarA
