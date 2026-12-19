import Connes.Phase3Small.Deck
import Connes.Phase3Gap.Lane
import Connes.Phase3Gap.LaneStart

namespace MIPStar.Connes.Phase3Small.DeckE
open Square Win Phase3Gap Crew Deck
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt (page fifth) T ε)

theorem e10_01 : (page fifth).Edge 10 7 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e10_23 : (page fifth).Edge 10 7 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e15_12 : (page fifth).Edge 15 19 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e15_13 : (page fifth).Edge 15 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e15_23 : (page fifth).Edge 15 5 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e16_01 : (page fifth).Edge 16 4 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e16_02 : (page fifth).Edge 16 23 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e16_03 : (page fifth).Edge 16 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e16_12 : (page fifth).Edge 16 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e16_23 : (page fifth).Edge 16 4 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e28_01 : (page fifth).Edge 28 7 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e28_03 : (page fifth).Edge 28 15 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e28_12 : (page fifth).Edge 28 15 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e28_23 : (page fifth).Edge 28 7 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e34_01 : (page fifth).Edge 34 4 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e34_03 : (page fifth).Edge 34 15 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e34_13 : (page fifth).Edge 34 25 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e37_01 : (page fifth).Edge 37 5 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e37_02 : (page fifth).Edge 37 23 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e37_13 : (page fifth).Edge 37 29 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e37_23 : (page fifth).Edge 37 5 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e3_03 : (page fifth).Edge 3 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e3_12 : (page fifth).Edge 3 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e46_01 : (page fifth).Edge 46 4 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e46_02 : (page fifth).Edge 46 29 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e46_13 : (page fifth).Edge 46 29 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e46_23 : (page fifth).Edge 46 7 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e47_01 : (page fifth).Edge 47 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e47_02 : (page fifth).Edge 47 29 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e47_13 : (page fifth).Edge 47 29 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e47_23 : (page fifth).Edge 47 4 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_01 : (page fifth).Edge 9 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e9_02 : (page fifth).Edge 9 26 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e9_03 : (page fifth).Edge 9 15 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_12 : (page fifth).Edge 9 15 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e9_13 : (page fifth).Edge 9 26 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem d15_03 : Lane.Dir s 28 15 0 3 :=
  Lane.via (by decide) e9_03 e9_13
    (Lane.known (Lane.first s 0 0 1) e9_01)

theorem d5_32 : Lane.Dir s 28 5 3 2 :=
  Lane.via (by decide) e15_23.flip e15_12
    (Lane.known (Lane.first s 2 3 1) e15_13.flip)

theorem d23_20 : Lane.Dir s 28 23 2 0 :=
  Lane.via (by decide) e16_02.flip e16_01.flip
    (Lane.known (Lane.first s 1 2 1) e16_12.flip)

theorem d29_31 : Lane.Dir s 76 29 3 1 :=
  Lane.via (by decide) e37_13.flip e37_01
    (Lane.link (Lane.go (d5_32 s) e37_23.flip) (Lane.go (d23_20 s) e37_02.flip))

theorem d4_10 : Lane.Dir s 28 4 1 0 :=
  Lane.via (by decide) e16_01.flip e16_02.flip
    (Lane.known (Lane.first s 1 1 2) e16_12)

theorem d7_32 : Lane.Dir s 124 7 3 2 :=
  Lane.via (by decide) e46_23.flip e46_02
    (Lane.link (Lane.go (d29_31 s) e46_13.flip) (Lane.go (d4_10 s) e46_01.flip))

theorem d7_01 : Lane.Dir s 172 7 0 1 :=
  Lane.via (by decide) e28_01 e28_12.flip
    (Lane.link (Lane.go (d15_03 s) e28_03) (Lane.go (d7_32 s) e28_23.flip))

theorem d15_12 : Lane.Dir s 28 15 1 2 :=
  Lane.via (by decide) e9_12 e9_02
    (Lane.known (Lane.first s 0 1 0) e9_01.flip)

theorem d4_23 : Lane.Dir s 43 4 2 3 :=
  Lane.via (by decide) e16_23 e16_03
    (Lane.go (d23_20 s) e16_02.flip)

theorem d29_20 : Lane.Dir s 139 29 2 0 :=
  Lane.via (by decide) e47_02.flip e47_01.flip
    (Lane.link (Lane.go (d4_23 s) e47_23) (Lane.go (d29_31 s) e47_13.flip))

theorem d4_01 : Lane.Dir s 43 4 0 1 :=
  Lane.via (by decide) e34_01 e34_13.flip
    (Lane.go (d15_03 s) e34_03)

theorem d7_23 : Lane.Dir s 202 7 2 3 :=
  Lane.via (by decide) e46_23 e46_13
    (Lane.link (Lane.go (d29_20 s) e46_02.flip) (Lane.go (d4_01 s) e46_01))

theorem d7_10 : Lane.Dir s 250 7 1 0 :=
  Lane.via (by decide) e28_01.flip e28_03.flip
    (Lane.link (Lane.go (d15_12 s) e28_12) (Lane.go (d7_23 s) e28_23))

theorem c7_01 : s.Cross 155 7 0 1 :=
  Lane.cross (d7_01 s) (d7_10 s) (by decide) (by decide)

theorem c7_23 : s.Cross 122 7 2 3 :=
  Lane.cross (d7_23 s) (d7_32 s) (by decide) (by decide)

#print axioms c7_01
#print axioms c7_23
end
end MIPStar.Connes.Phase3Small.DeckE
