import Connes.Phase3Small.DorySeed
import Connes.Phase3Gap.Lane
import Connes.Phase3Gap.LaneStart

namespace MIPStar.Connes.Phase3Small.DoryMore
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

theorem e12_01 : (page first).Edge 12 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e12_03 : (page first).Edge 12 18 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e12_12 : (page first).Edge 12 18 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e12_23 : (page first).Edge 12 0 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e13_02 : (page first).Edge 13 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e13_03 : (page first).Edge 13 14 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e13_12 : (page first).Edge 13 14 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e13_13 : (page first).Edge 13 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e16_03 : (page first).Edge 16 1 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e16_12 : (page first).Edge 16 1 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e40_01 : (page first).Edge 40 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e40_02 : (page first).Edge 40 24 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e40_03 : (page first).Edge 40 14 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e40_12 : (page first).Edge 40 14 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e40_13 : (page first).Edge 40 24 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e41_03 : (page first).Edge 41 16 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e41_12 : (page first).Edge 41 16 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e42_02 : (page first).Edge 42 24 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e42_03 : (page first).Edge 42 16 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e42_12 : (page first).Edge 42 18 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e42_13 : (page first).Edge 42 24 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e43_03 : (page first).Edge 43 18 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e43_12 : (page first).Edge 43 18 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e46_01 : (page first).Edge 46 4 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e46_23 : (page first).Edge 46 7 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e47_01 : (page first).Edge 47 0 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e47_23 : (page first).Edge 47 4 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

variable (safe : Safe s)

theorem d24_13 : Lane.Dir s 28 24 1 3 :=
  Lane.via (by decide) e40_13 e40_03
    (Lane.known (Lane.first s 0 1 0) e40_01.flip)

include safe in
theorem d18_12 : Lane.Dir s 1002 18 1 2 :=
  Lane.via (by decide) e42_12 e42_02
    (Lane.link (Lane.go (d24_13 s) e42_13) (Lane.go (Dory.d16_30 s safe) e42_03.flip))

include safe in
theorem d18_03 : Lane.Dir s 1035 18 0 3 :=
  Lane.via (by decide) e12_03 e12_23
    (Lane.link (Lane.known (Lane.first s 0 0 1) e12_01) (Lane.go (d18_12 s safe) e12_12))

theorem d14_03 : Lane.Dir s 28 14 0 3 :=
  Lane.via (by decide) e40_03 e40_13
    (Lane.known (Lane.first s 0 0 1) e40_01)

theorem d14_21 : Lane.Dir s 61 14 2 1 :=
  Lane.via (by decide) e13_12.flip e13_13.flip
    (Lane.link (Lane.known (Lane.first s 2 2 0) e13_02.flip) (Lane.go (d14_03 s) e13_03))

theorem d24_20 : Lane.Dir s 76 24 2 0 :=
  Lane.via (by decide) e40_02.flip e40_01.flip
    (Lane.go (d14_21 s) e40_12.flip)

include safe in
theorem d18_21 : Lane.Dir s 914 18 2 1 :=
  Lane.via (by decide) e42_12.flip e42_13.flip
    (Lane.link (Lane.go (d24_20 s) e42_02.flip) (Lane.go (Dory.d16_03 s safe) e42_03))

include safe in
theorem d18_30 : Lane.Dir s 947 18 3 0 :=
  Lane.via (by decide) e12_03.flip e12_01.flip
    (Lane.link (Lane.known (Lane.first s 0 3 2) e12_23.flip) (Lane.go (d18_21 s safe) e12_12.flip))

theorem d11_23 : Lane.Dir s 28 11 2 3 :=
  Lane.via (by decide) e11_23 e11_13
    (Lane.known (Lane.first s 1 2 1) e11_12.flip)

theorem d30_31 : Lane.Dir s 28 30 3 1 :=
  Lane.via (by decide) e11_13.flip e11_01
    (Lane.known (Lane.first s 1 3 0) e11_03.flip)

theorem d11_32 : Lane.Dir s 43 11 3 2 :=
  Lane.via (by decide) e11_23.flip e11_12
    (Lane.go (d30_31 s) e11_13.flip)

theorem d11_01 : Lane.Dir s 28 11 0 1 :=
  Lane.via (by decide) e11_01 e11_13.flip
    (Lane.known (Lane.first s 1 0 3) e11_03)

theorem d30_13 : Lane.Dir s 28 30 1 3 :=
  Lane.via (by decide) e11_13 e11_23
    (Lane.known (Lane.first s 1 1 2) e11_12)

theorem d11_10 : Lane.Dir s 43 11 1 0 :=
  Lane.via (by decide) e11_01.flip e11_03.flip
    (Lane.go (d30_13 s) e11_13)

theorem d25_20 : Lane.Dir s 28 25 2 0 :=
  Lane.via (by decide) e10_02.flip e10_01.flip
    (Lane.known (Lane.first s 1 2 1) e10_12.flip)

theorem d7_23 : Lane.Dir s 43 7 2 3 :=
  Lane.via (by decide) e10_23 e10_03
    (Lane.go (d25_20 s) e10_02.flip)

theorem d7_32 : Lane.Dir s 28 7 3 2 :=
  Lane.via (by decide) e10_23.flip e10_02
    (Lane.known (Lane.first s 1 3 0) e10_03.flip)

include safe in
theorem c18_03 : s.Cross 704 18 0 3 :=
  Lane.cross (d18_03 s safe) (d18_30 s safe) (by decide) (by decide)

include safe in
theorem c18_12 : s.Cross 681 18 1 2 :=
  Lane.cross (d18_12 s safe) (d18_21 s safe) (by decide) (by decide)

theorem c11_23 : s.Cross 29 11 2 3 :=
  Lane.cross (d11_23 s) (d11_32 s) (by decide) (by decide)

theorem c11_01 : s.Cross 29 11 0 1 :=
  Lane.cross (d11_01 s) (d11_10 s) (by decide) (by decide)

include safe in
theorem c16_03 : s.Cross 631 16 0 3 :=
  Lane.cross (Dory.d16_03 s safe) (Dory.d16_30 s safe) (by decide) (by decide)

include safe in
theorem c16_12 : s.Cross 631 16 1 2 :=
  Lane.cross (Dory.d16_12 s safe) (Dory.d16_21 s safe) (by decide) (by decide)

include safe in
theorem c4_01 : s.Cross 1603 4 0 1 :=
  Lane.cross (Dory.d4_01 s safe) (Dory.d4_10 s safe) (by decide) (by decide)

include safe in
theorem c4_23 : s.Cross 1603 4 2 3 :=
  Lane.cross (Dory.d4_23 s safe) (Dory.d4_32 s safe) (by decide) (by decide)

theorem c7_23 : s.Cross 29 7 2 3 :=
  Lane.cross (d7_23 s) (d7_32 s) (by decide) (by decide)

#print axioms c18_03
#print axioms c18_12
#print axioms c11_23
#print axioms c11_01
#print axioms c16_03
#print axioms c16_12
#print axioms c4_01
#print axioms c4_23
#print axioms c7_23
end
end MIPStar.Connes.Phase3Small.DoryMore
