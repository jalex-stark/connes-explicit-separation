import Connes.Phase3Small.Deck
import Connes.Phase3Gap.Lane
import Connes.Phase3Gap.LaneStart

namespace MIPStar.Connes.Phase3Small.DeckD
open Square Win Phase3Gap Crew Deck
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt (page fourth) T ε)

theorem e15_01 : (page fourth).Edge 15 5 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e15_03 : (page fourth).Edge 15 19 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e15_12 : (page fourth).Edge 15 19 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e15_13 : (page fourth).Edge 15 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e15_23 : (page fourth).Edge 15 5 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e16_01 : (page fourth).Edge 16 4 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e16_02 : (page fourth).Edge 16 23 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e16_03 : (page fourth).Edge 16 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e16_12 : (page fourth).Edge 16 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e16_23 : (page fourth).Edge 16 4 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e37_01 : (page fourth).Edge 37 5 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e37_02 : (page fourth).Edge 37 23 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e37_13 : (page fourth).Edge 37 29 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e37_23 : (page fourth).Edge 37 5 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e46_02 : (page fourth).Edge 46 29 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e46_13 : (page fourth).Edge 46 29 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e47_01 : (page fourth).Edge 47 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e47_02 : (page fourth).Edge 47 29 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e47_13 : (page fourth).Edge 47 29 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e47_23 : (page fourth).Edge 47 4 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem d5_10 : Lane.Dir s 28 5 1 0 :=
  Lane.via (by decide) e15_01.flip e15_03.flip
    (Lane.known (Lane.first s 2 1 3) e15_13)

theorem d23_02 : Lane.Dir s 28 23 0 2 :=
  Lane.via (by decide) e16_02 e16_23.flip
    (Lane.known (Lane.first s 1 0 3) e16_03)

theorem d29_13 : Lane.Dir s 76 29 1 3 :=
  Lane.via (by decide) e37_13 e37_23
    (Lane.link (Lane.go (d5_10 s) e37_01.flip) (Lane.go (d23_02 s) e37_02))

theorem d29_02 : Lane.Dir s 109 29 0 2 :=
  Lane.via (by decide) e47_02 e47_23.flip
    (Lane.link (Lane.known (Lane.first s 0 0 1) e47_01) (Lane.go (d29_13 s) e47_13))

theorem d23_20 : Lane.Dir s 28 23 2 0 :=
  Lane.via (by decide) e16_02.flip e16_01.flip
    (Lane.known (Lane.first s 1 2 1) e16_12.flip)

theorem d4_23 : Lane.Dir s 43 4 2 3 :=
  Lane.via (by decide) e16_23 e16_03
    (Lane.go (d23_20 s) e16_02.flip)

theorem d5_32 : Lane.Dir s 28 5 3 2 :=
  Lane.via (by decide) e15_23.flip e15_12
    (Lane.known (Lane.first s 2 3 1) e15_13.flip)

theorem d29_31 : Lane.Dir s 76 29 3 1 :=
  Lane.via (by decide) e37_13.flip e37_01
    (Lane.link (Lane.go (d5_32 s) e37_23.flip) (Lane.go (d23_20 s) e37_02.flip))

theorem d29_20 : Lane.Dir s 139 29 2 0 :=
  Lane.via (by decide) e47_02.flip e47_01.flip
    (Lane.link (Lane.go (d4_23 s) e47_23) (Lane.go (d29_31 s) e47_13.flip))

theorem c29_02 : s.Cross 91 29 0 2 :=
  Lane.cross (d29_02 s) (d29_20 s) (by decide) (by decide)

theorem c29_13 : s.Cross 57 29 1 3 :=
  Lane.cross (d29_13 s) (d29_31 s) (by decide) (by decide)

#print axioms c29_02
#print axioms c29_13
end
end MIPStar.Connes.Phase3Small.DeckD
