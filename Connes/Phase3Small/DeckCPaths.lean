import Connes.Phase3Small.Deck
import Connes.Phase3Gap.Lane
import Connes.Phase3Gap.LaneStart

namespace MIPStar.Connes.Phase3Small.DeckC
open Square Win Phase3Gap Crew Deck
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt (page third) T ε)

theorem e11_01 : (page third).Edge 11 11 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e11_03 : (page third).Edge 11 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e11_12 : (page third).Edge 11 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e11_13 : (page third).Edge 11 30 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e11_23 : (page third).Edge 11 11 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e16_03 : (page third).Edge 16 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e16_12 : (page third).Edge 16 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e34_01 : (page third).Edge 34 4 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e34_03 : (page third).Edge 34 15 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e34_12 : (page third).Edge 34 15 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e34_13 : (page third).Edge 34 25 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e34_23 : (page third).Edge 34 4 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e41_02 : (page third).Edge 41 30 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e41_13 : (page third).Edge 41 30 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e43_01 : (page third).Edge 43 11 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e43_02 : (page third).Edge 43 30 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e43_03 : (page third).Edge 43 18 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e43_12 : (page third).Edge 43 18 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e43_23 : (page third).Edge 43 11 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_01 : (page third).Edge 9 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e9_02 : (page third).Edge 9 26 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e9_03 : (page third).Edge 9 15 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_12 : (page third).Edge 9 15 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e9_13 : (page third).Edge 9 26 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e9_23 : (page third).Edge 9 0 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem d15_03 : Lane.Dir s 28 15 0 3 :=
  Lane.via (by decide) e9_03 e9_13
    (Lane.known (Lane.first s 0 0 1) e9_01)

theorem d4_01 : Lane.Dir s 43 4 0 1 :=
  Lane.via (by decide) e34_01 e34_13.flip
    (Lane.go (d15_03 s) e34_03)

theorem d15_12 : Lane.Dir s 28 15 1 2 :=
  Lane.via (by decide) e9_12 e9_02
    (Lane.known (Lane.first s 0 1 0) e9_01.flip)

theorem d25_13 : Lane.Dir s 43 25 1 3 :=
  Lane.via (by decide) e34_13 e34_23
    (Lane.go (d15_12 s) e34_12)

theorem d4_10 : Lane.Dir s 58 4 1 0 :=
  Lane.via (by decide) e34_01.flip e34_03.flip
    (Lane.go (d25_13 s) e34_13)

theorem d15_21 : Lane.Dir s 28 15 2 1 :=
  Lane.via (by decide) e9_12.flip e9_13.flip
    (Lane.known (Lane.first s 0 2 3) e9_23)

theorem d4_23 : Lane.Dir s 43 4 2 3 :=
  Lane.via (by decide) e34_23 e34_13
    (Lane.go (d15_21 s) e34_12.flip)

theorem d15_30 : Lane.Dir s 28 15 3 0 :=
  Lane.via (by decide) e9_03.flip e9_02.flip
    (Lane.known (Lane.first s 0 3 2) e9_23.flip)

theorem d25_31 : Lane.Dir s 43 25 3 1 :=
  Lane.via (by decide) e34_13.flip e34_01
    (Lane.go (d15_30 s) e34_03.flip)

theorem d4_32 : Lane.Dir s 58 4 3 2 :=
  Lane.via (by decide) e34_23.flip e34_12
    (Lane.go (d25_31 s) e34_13.flip)

theorem d11_01 : Lane.Dir s 28 11 0 1 :=
  Lane.via (by decide) e11_01 e11_13.flip
    (Lane.known (Lane.first s 1 0 3) e11_03)

theorem d30_02 : Lane.Dir s 43 30 0 2 :=
  Lane.via (by decide) e43_02 e43_12
    (Lane.go (d11_01 s) e43_01)

theorem d11_23 : Lane.Dir s 28 11 2 3 :=
  Lane.via (by decide) e11_23 e11_13
    (Lane.known (Lane.first s 1 2 1) e11_12.flip)

theorem d30_20 : Lane.Dir s 43 30 2 0 :=
  Lane.via (by decide) e43_02.flip e43_03.flip
    (Lane.go (d11_23 s) e43_23)

theorem d30_13 : Lane.Dir s 28 30 1 3 :=
  Lane.via (by decide) e11_13 e11_23
    (Lane.known (Lane.first s 1 1 2) e11_12)

theorem d30_31 : Lane.Dir s 28 30 3 1 :=
  Lane.via (by decide) e11_13.flip e11_01
    (Lane.known (Lane.first s 1 3 0) e11_03.flip)

theorem c4_01 : s.Cross 39 4 0 1 :=
  Lane.cross (d4_01 s) (d4_10 s) (by decide) (by decide)

theorem c4_23 : s.Cross 39 4 2 3 :=
  Lane.cross (d4_23 s) (d4_32 s) (by decide) (by decide)

theorem c30_02 : s.Cross 33 30 0 2 :=
  Lane.cross (d30_02 s) (d30_20 s) (by decide) (by decide)

theorem c30_13 : s.Cross 23 30 1 3 :=
  Lane.cross (d30_13 s) (d30_31 s) (by decide) (by decide)

#print axioms c4_01
#print axioms c4_23
#print axioms c30_02
#print axioms c30_13
end
end MIPStar.Connes.Phase3Small.DeckC
