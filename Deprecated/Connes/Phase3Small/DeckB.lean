import Deprecated.Connes.Phase3Small.DeckBPaths
import Deprecated.Connes.Phase3Small.CrewGame
import Deprecated.Connes.Phase3Small.CrewReverse

namespace MIPStar.Connes.Phase3Small.DeckB
open Square Win Phase3Gap Crew Deck
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt (page second) T ε)

theorem move34 : Moves s 34 0 144 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 34, spare second 34 y = true → y = 4 ∨ y = 25 := by decide +kernel
  rcases l y t r with rfl|rfl
  · rw [target,if_pos (show table.color 4 = 0 from rfl)]
    exact ⟨_,(horizontal s 0 4 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩
  · have w : ∀ a b, table.check 34 25 a b = false → OnSide 1 3 ((page second).color 25) (side ((page second).col 25) b) := by decide
    rw [target,if_neg (by decide)]
    rcases w a b z with f
    · exact ⟨_,rotate (c:=0) (c25_13 s) e33_13 (by decide) f 144 (by decide)⟩

theorem row34 : Works s 34 0 383 := by
  refine ⟨rfl,by decide,184,144,by decide,?_,move34 s⟩
  have h := Crew.both (c:=0) (g:=1) (c15_03 s) (c15_12 s) e34_03 e34_12
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem move43 : Moves s 43 2 64 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 43, spare second 43 y = true → y = 11 ∨ y = 30 := by decide +kernel
  rcases l y t r with rfl|rfl
  · have w : ∀ a b, table.check 43 11 a b = false → OnSide 2 3 ((page second).color 11) (side ((page second).col 11) b) ∨ OnSide 0 1 ((page second).color 11) (side ((page second).col 11) b) := by decide
    rw [target,if_neg (by decide)]
    rcases w a b z with f|f
    · exact ⟨_,rotate (c:=2) (c11_23 s) e11_23 (by decide) f 64 (by decide)⟩
    · exact ⟨_,rotate (c:=2) (c11_01 s) e11_01 (by decide) f 64 (by decide)⟩
  · rw [target,if_pos (show table.color 30 = 2 from rfl)]
    exact ⟨_,(horizontal s 2 30 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

theorem row43 : Works s 43 2 383 := by
  refine ⟨rfl,by decide,636,64,by decide,?_,move43 s⟩
  have h := Crew.both (c:=2) (g:=1) (c18_03 s) (c18_12 s) e43_03 e43_12
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem stage : Stage second third 383 := by
  intro d k T ε s x e
  have h : ∀ x, second x ≠ third x → x = 34 ∨ x = 43 := by decide +kernel
  rcases h x e with rfl|rfl
  · exact ⟨0,row34 s⟩
  · exact ⟨2,row43 s⟩

end
end MIPStar.Connes.Phase3Small.DeckB
