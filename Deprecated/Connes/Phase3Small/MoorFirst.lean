import Deprecated.Connes.Phase3Small.MoorGame
import Deprecated.Connes.Phase3Small.MoorRotate
import Deprecated.Connes.Phase3Small.OarA

namespace MIPStar.Connes.Phase3Small.Moor
open Square Win Phase3Gap Crew Oar
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

def remain : Gates := fun x => if x=34 then none else second x

variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt (page first) T ε)

theorem e34_03 : (page first).Edge 34 15 0 3 false :=
  ⟨rfl, 1, Or.inl rfl, rfl⟩

theorem e34_12 : (page first).Edge 34 15 1 2 false :=
  ⟨rfl, 0, Or.inl rfl, rfl⟩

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

theorem c15_03 : s.Cross 23 15 0 3 :=
  Lane.cross (d15_03 s) (d15_30 s) (by decide) (by decide)

theorem c15_12 : s.Cross 23 15 1 2 :=
  Lane.cross (d15_12 s) (d15_21 s) (by decide) (by decide)

theorem move34 (safe : Safe s) : Moves s 34 0 687 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 34, spare first 34 y = true → y = 4 ∨ y = 25 := by decide +kernel
  rcases l y t r with rfl|rfl
  · rw [target,if_pos (show table.color 4 = 0 from rfl)]
    exact ⟨_,(horizontal s 0 4 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩
  · have w : ∀ a b, table.check 34 25 a b = false →
        OnSide 1 3 ((page first).color 25) (side ((page first).col 25) b) := by decide
    rw [target,if_neg (by decide)]
    exact ⟨_,(rotate25 s safe (w a b z)).mono (by push_cast; linarith)⟩

theorem row34 (safe : Safe s) : Works s 34 0 797 := by
  refine ⟨rfl,by decide,184,687,by decide,?_,move34 s safe⟩
  have h := Crew.both (c:=0) (g:=1) (c15_03 s) (c15_12 s) e34_03 e34_12
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem first_stage : Moor.Stage first remain 797 := by
  intro d k T ε s p x e
  by_cases t : x = 34
  · subst x
    exact ⟨0,row34 s p⟩
  · apply OarA.stage s x
    simpa [remain,t] using e

end
end MIPStar.Connes.Phase3Small.Moor
