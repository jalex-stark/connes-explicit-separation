import Connes.Phase3Small.Deck
import Connes.Phase3Gap.Lane
import Connes.Phase3Gap.LaneStart

namespace MIPStar.Connes.Phase3Small.DeckA
open Square Win Phase3Gap Crew Deck
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt (page first) T ε)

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

theorem e33_01 : (page first).Edge 33 8 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e33_23 : (page first).Edge 33 8 2 3 false :=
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

theorem e5_12 : (page first).Edge 5 17 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e5_13 : (page first).Edge 5 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e5_23 : (page first).Edge 5 9 2 3 false :=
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

theorem d17_12 : Lane.Dir s 28 17 1 2 :=
  Lane.via (by decide) e5_12 e5_23.flip
    (Lane.known (Lane.first s 2 1 3) e5_13)

theorem d17_03 : Lane.Dir s 61 17 0 3 :=
  Lane.via (by decide) e6_03 e6_23
    (Lane.link (Lane.known (Lane.first s 0 0 1) e6_01) (Lane.go (d17_12 s) e6_12))

theorem d30_31 : Lane.Dir s 28 30 3 1 :=
  Lane.via (by decide) e11_13.flip e11_01
    (Lane.known (Lane.first s 1 3 0) e11_03.flip)

theorem d11_32 : Lane.Dir s 43 11 3 2 :=
  Lane.via (by decide) e11_23.flip e11_12
    (Lane.go (d30_31 s) e11_13.flip)

theorem d10_01 : Lane.Dir s 124 10 0 1 :=
  Lane.via (by decide) e38_01 e38_12.flip
    (Lane.link (Lane.go (d17_03 s) e38_03) (Lane.go (d11_32 s) e38_23.flip))

theorem d11_23 : Lane.Dir s 28 11 2 3 :=
  Lane.via (by decide) e11_23 e11_13
    (Lane.known (Lane.first s 1 2 1) e11_12.flip)

theorem d10_10 : Lane.Dir s 76 10 1 0 :=
  Lane.via (by decide) e38_01.flip e38_03.flip
    (Lane.link (Lane.go (d17_12 s) e38_12) (Lane.go (d11_23 s) e38_23))

theorem d26_20 : Lane.Dir s 28 26 2 0 :=
  Lane.via (by decide) e9_02.flip e9_03.flip
    (Lane.known (Lane.first s 0 2 3) e9_23)

theorem d10_23 : Lane.Dir s 172 10 2 3 :=
  Lane.via (by decide) e44_23 e44_13
    (Lane.link (Lane.go (d26_20 s) e44_02.flip) (Lane.go (d10_01 s) e44_01))

theorem d26_31 : Lane.Dir s 28 26 3 1 :=
  Lane.via (by decide) e9_13.flip e9_12.flip
    (Lane.known (Lane.first s 0 3 2) e9_23.flip)

theorem d10_32 : Lane.Dir s 124 10 3 2 :=
  Lane.via (by decide) e44_23.flip e44_02
    (Lane.link (Lane.go (d26_31 s) e44_13.flip) (Lane.go (d10_10 s) e44_01.flip))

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

theorem d28_02 : Lane.Dir s 43 28 0 2 :=
  Lane.via (by decide) e3_02 e3_12
    (Lane.go (d8_01 s) e3_01)

theorem d28_20 : Lane.Dir s 28 28 2 0 :=
  Lane.via (by decide) e3_02.flip e3_01.flip
    (Lane.known (Lane.first s 1 2 1) e3_12.flip)

theorem d28_13 : Lane.Dir s 43 28 1 3 :=
  Lane.via (by decide) e3_13 e3_03
    (Lane.go (d8_10 s) e3_01.flip)

theorem d28_31 : Lane.Dir s 28 28 3 1 :=
  Lane.via (by decide) e3_13.flip e3_01
    (Lane.known (Lane.first s 1 3 0) e3_03.flip)

theorem c10_01 : s.Cross 76 10 0 1 :=
  Lane.cross (d10_01 s) (d10_10 s) (by decide) (by decide)

theorem c10_23 : s.Cross 109 10 2 3 :=
  Lane.cross (d10_23 s) (d10_32 s) (by decide) (by decide)

theorem c8_01 : s.Cross 23 8 0 1 :=
  Lane.cross (d8_01 s) (d8_10 s) (by decide) (by decide)

theorem c8_23 : s.Cross 46 8 2 3 :=
  Lane.cross (d8_23 s) (d8_32 s) (by decide) (by decide)

theorem c28_02 : s.Cross 29 28 0 2 :=
  Lane.cross (d28_02 s) (d28_20 s) (by decide) (by decide)

theorem c28_13 : s.Cross 29 28 1 3 :=
  Lane.cross (d28_13 s) (d28_31 s) (by decide) (by decide)

#print axioms c10_01
#print axioms c10_23
#print axioms c8_01
#print axioms c8_23
#print axioms c28_02
#print axioms c28_13
end
end MIPStar.Connes.Phase3Small.DeckA
