import Connes.Phase3Small.Twig
import Connes.FocusLinks

/-! Exchange paths for the retained axis of row 33. -/
namespace MIPStar.Connes.Phase3Small.Twig
open Square Win
noncomputable section
set_option maxRecDepth 16384

theorem e33_01 : page.Edge 33 8 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e33_23 : page.Edge 33 8 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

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

theorem e4_01 : page.Edge 4 8 0 1 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e4_02 : page.Edge 4 2 0 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

theorem e4_13 : page.Edge 4 2 1 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e4_23 : page.Edge 4 8 2 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt page T ε)

theorem c8_01 : s.Cross 100 8 0 1 := Attempt.joint
    (Attempt.via_one (by decide) e3_01 e3_13.flip
      (s.first 1 0 3) e3_03)
    (Attempt.via_one (by decide) e3_01.flip e3_02.flip
      (s.first 1 1 2) e3_12)

theorem c8_23 : s.Cross 300 8 2 3 := Attempt.joint
    (Attempt.via_two (by decide) e4_23 e4_13
      (s.first 2 2 0) e4_02.flip
      (c8_01 s) e4_01)
    (Attempt.via_two (by decide) e4_23.flip e4_02
      (s.first 2 3 1) e4_13.flip
      (c8_01 s).flip e4_01.flip)

#print axioms c8_01
#print axioms c8_23
end
end MIPStar.Connes.Phase3Small.Twig
