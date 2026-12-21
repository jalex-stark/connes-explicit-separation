import Deprecated.Connes.Phase3Small.Birch
import Deprecated.Connes.FocusLinks

/-! Exchange paths avoiding both missing signs. In particular D18
comes from the D24 square at row 42 and the B0 square at row 12.
The two target sides use the D8 and D16 squares, respectively. -/
namespace MIPStar.Connes.Phase3Small.Birch
open Square Win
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

theorem e33_02 : page.Edge 33 26 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e33_13 : page.Edge 33 25 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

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

theorem e40_12 : page.Edge 40 14 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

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

theorem c15_03 : s.Cross 100 15 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e9_03 e9_13
      (s.first 0 0 1) e9_01)
    (Attempt.via_one (by decide) e9_03.flip e9_02.flip
      (s.first 0 3 2) e9_23.flip)

theorem c15_12 : s.Cross 100 15 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e9_12 e9_02
      (s.first 0 1 0) e9_01.flip)
    (Attempt.via_one (by decide) e9_12.flip e9_13.flip
      (s.first 0 2 3) e9_23)

theorem c17_12 : s.Cross 100 17 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e5_12 e5_23.flip
      (s.first 2 1 3) e5_13)
    (Attempt.via_one (by decide) e5_12.flip e5_01
      (s.first 2 2 0) e5_02.flip)

theorem c9_23 : s.Cross 160 9 2 3 := Attempt.joint
    (Attempt.via_one (by decide) e5_23 e5_13
      (c17_12 s).flip e5_12.flip)
    (Attempt.via_one (by decide) e5_23.flip e5_12
      (s.first 2 3 1) e5_13.flip)

theorem c24_13 : s.Cross 220 24 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e40_13 e40_03
      (s.first 0 1 0) e40_01.flip)
    (Attempt.via_one (by decide) e40_13.flip e40_12.flip
      (c9_23 s).flip e40_23.flip)

theorem c16_03 : s.Cross 100 16 0 3 := Attempt.joint
    (Attempt.via_one (by decide) e7_03 e7_23
      (s.first 2 0 2) e7_02)
    (Attempt.via_one (by decide) e7_03.flip e7_01.flip
      (s.first 2 3 1) e7_13.flip)

theorem c24_02 : s.Cross 220 24 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e40_02 e40_12
      (s.first 0 0 1) e40_01)
    (Attempt.via_one (by decide) e40_02.flip e40_03.flip
      (c9_23 s) e40_23)

theorem c18_12 : s.Cross 660 18 1 2 := Attempt.joint
    (Attempt.via_two (by decide) e42_12 e42_02
      (c24_13 s) e42_13
      (c16_03 s).flip e42_03.flip)
    (Attempt.via_two (by decide) e42_12.flip e42_13.flip
      (c24_02 s).flip e42_02.flip
      (c16_03 s) e42_03)

theorem c18_03 : s.Cross 1420 18 0 3 := Attempt.joint
    (Attempt.via_two (by decide) e12_03 e12_23
      (s.first 0 0 1) e12_01
      (c18_12 s) e12_12)
    (Attempt.via_two (by decide) e12_03.flip e12_01.flip
      (s.first 0 3 2) e12_23.flip
      (c18_12 s).flip e12_12.flip)

theorem c8_01 : s.Cross 100 8 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e3_01 e3_13.flip
      (s.first 1 0 3) e3_03)
    (Attempt.via_one (by decide) e3_01.flip e3_02.flip
      (s.first 1 1 2) e3_12)

theorem c26_02 : s.Cross 100 26 0 2 := Attempt.joint
    (Attempt.via_one (by decide) e9_02 e9_12
      (s.first 0 0 1) e9_01)
    (Attempt.via_one (by decide) e9_02.flip e9_03.flip
      (s.first 0 2 3) e9_23)

theorem c8_23 : s.Cross 300 8 2 3 := Attempt.joint
    (Attempt.via_two (by decide) e4_23 e4_13
      (s.first 2 2 0) e4_02.flip
      (c8_01 s) e4_01)
    (Attempt.via_two (by decide) e4_23.flip e4_02
      (s.first 2 3 1) e4_13.flip
      (c8_01 s).flip e4_01.flip)

theorem c25_13 : s.Cross 620 25 1 3 := Attempt.joint
    (Attempt.via_two (by decide) e33_13 e33_23
      (c8_01 s).flip e33_01.flip
      (c26_02 s) e33_02)
    (Attempt.via_two (by decide) e33_13.flip e33_01
      (c8_23 s).flip e33_23.flip
      (c26_02 s).flip e33_02.flip)

theorem c30_13 : s.Cross 100 30 1 3 := Attempt.joint
    (Attempt.via_one (by decide) e11_13 e11_23
      (s.first 1 1 2) e11_12)
    (Attempt.via_one (by decide) e11_13.flip e11_01
      (s.first 1 3 0) e11_03.flip)

theorem c16_12 : s.Cross 100 16 1 2 := Attempt.joint
    (Attempt.via_one (by decide) e7_12 e7_23.flip
      (s.first 2 1 3) e7_13)
    (Attempt.via_one (by decide) e7_12.flip e7_01
      (s.first 2 2 0) e7_02.flip)

theorem c30_02 : s.Cross 420 30 0 2 := Attempt.joint
    (Attempt.via_two (by decide) e41_02 e41_12
      (c16_03 s) e41_03
      (c30_13 s).flip e41_13.flip)
    (Attempt.via_two (by decide) e41_02.flip e41_03.flip
      (c16_12 s).flip e41_12.flip
      (c30_13 s) e41_13)

#print axioms c15_03
#print axioms c15_12
#print axioms c18_03
#print axioms c18_12
#print axioms c25_13
#print axioms c30_02
end
end MIPStar.Connes.Phase3Small.Birch
