import Deprecated.Connes.Phase3Small.OarAPaths
import Deprecated.Connes.Phase3Small.CrewGame
import Deprecated.Connes.Phase3Small.CrewReverse

namespace MIPStar.Connes.Phase3Small.OarA
open Square Win Phase3Gap Crew Oar
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt (page first) T ε)

theorem move7 : Moves s 7 1 24 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 7, spare first 7 y = true → y = 2 ∨ y = 16 := by decide +kernel
  rcases l y t r with rfl|rfl
  · have w : ∀ a b, table.check 7 2 a b = false → OnSide 0 2 ((page first).color 2) (side ((page first).col 2) b) ∨ OnSide 1 3 ((page first).color 2) (side ((page first).col 2) b) := by decide
    rw [target,if_neg (by decide)]
    rcases w a b z with f|f
    · exact ⟨_,rotate (c:=1) (Lane.first s 2 0 2) e4_02 (by decide) f 24 (by decide)⟩
    · exact ⟨_,rotate (c:=1) (Lane.first s 2 1 3) e4_13 (by decide) f 24 (by decide)⟩
  · rw [target,if_pos (show table.color 16 = 1 from rfl)]
    exact ⟨_,(reversed s 1 16 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

theorem row7 : Works s 7 1 797 := by
  refine ⟨rfl,by decide,1544,24,by decide,?_,move7 s⟩
  have h := Crew.both (c:=1) (g:=0) (c10_01 s) (c10_23 s) e7_01 e7_23
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem move33 : Moves s 33 2 1 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 33, spare first 33 y = true → y = 25 ∨ y = 26 := by decide +kernel
  rcases l y t r with rfl|rfl
  · rw [target,if_pos (show table.color 25 = 2 from rfl)]
    exact ⟨_,(horizontal s 2 25 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩
  · rw [target,if_pos (show table.color 26 = 2 from rfl)]
    exact ⟨_,(horizontal s 2 26 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

theorem row33 : Works s 33 2 797 := by
  refine ⟨rfl,by decide,276,1,by decide,?_,move33 s⟩
  have h := Crew.both (c:=2) (g:=0) (c8_01 s) (c8_23 s) e33_01 e33_23
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem move39 : Moves s 39 1 1 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 39, spare first 39 y = true → y = 16 := by decide +kernel
  rcases l y t r with rfl
  · rw [target,if_pos (show table.color 16 = 1 from rfl)]
    exact ⟨_,(reversed s 1 16 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

theorem row39 : Works s 39 1 797 := by
  refine ⟨rfl,by decide,232,1,by decide,?_,move39 s⟩
  have h := Crew.both (c:=1) (g:=2) (c28_02 s) (c28_13 s) e39_02 e39_13
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem move5 : Moves s 5 0 326 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 5, spare first 5 y = true → y = 9 ∨ y = 17 := by decide +kernel
  rcases l y t r with rfl|rfl
  · rw [target,if_pos (show table.color 9 = 0 from rfl)]
    exact ⟨_,(horizontal s 0 9 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩
  · have w : ∀ a b, table.check 5 17 a b = false → OnSide 1 2 ((page first).color 17) (side ((page first).col 17) b) := by decide
    rw [target,if_neg (by decide)]
    rcases w a b z with f
    · exact ⟨_,rotate (c:=0) (c17_12 s) e6_12 (by decide) f 326 (by decide)⟩

theorem row5 : Works s 5 0 797 := by
  refine ⟨rfl,by decide,72,326,by decide,?_,move5 s⟩
  have h := Crew.both (c:=0) (g:=2) (Lane.first s 2 0 2) (Lane.first s 2 1 3) e5_02 e5_13
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem move36 : Moves s 36 0 1 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 36, spare first 36 y = true → y = 6 := by decide +kernel
  rcases l y t r with rfl
  · rw [target,if_pos (show table.color 6 = 0 from rfl)]
    exact ⟨_,(horizontal s 0 6 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

theorem row36 : Works s 36 0 797 := by
  refine ⟨rfl,by decide,184,1,by decide,?_,move36 s⟩
  have h := Crew.both (c:=0) (g:=2) (c26_02 s) (c26_13 s) e36_02 e36_13
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem move26 : Moves s 26 0 1 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 26, spare first 26 y = true → y = 9 := by decide +kernel
  rcases l y t r with rfl
  · rw [target,if_pos (show table.color 9 = 0 from rfl)]
    exact ⟨_,(horizontal s 0 9 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

theorem row26 : Works s 26 0 797 := by
  refine ⟨rfl,by decide,184,1,by decide,?_,move26 s⟩
  have h := Crew.both (c:=0) (g:=2) (c25_02 s) (c26_13 s) e26_02 e26_13
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem move32 : Moves s 32 0 1 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 32, spare first 32 y = true → y = 9 := by decide +kernel
  rcases l y t r with rfl
  · rw [target,if_pos (show table.color 9 = 0 from rfl)]
    exact ⟨_,(horizontal s 0 9 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

theorem row32 : Works s 32 0 797 := by
  refine ⟨rfl,by decide,584,1,by decide,?_,move32 s⟩
  have h := Crew.both (c:=0) (g:=1) (c17_03 s) (Lane.first s 1 1 2) e32_03 e32_12
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem stage : Stage first second 797 := by
  intro d k T ε s x e
  have h : ∀ x, first x ≠ second x → x = 7 ∨ x = 33 ∨ x = 39 ∨ x = 5 ∨ x = 36 ∨ x = 26 ∨ x = 32 := by decide +kernel
  rcases h x e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,row7 s⟩
  · exact ⟨2,row33 s⟩
  · exact ⟨1,row39 s⟩
  · exact ⟨0,row5 s⟩
  · exact ⟨0,row36 s⟩
  · exact ⟨0,row26 s⟩
  · exact ⟨0,row32 s⟩

end
end MIPStar.Connes.Phase3Small.OarA
