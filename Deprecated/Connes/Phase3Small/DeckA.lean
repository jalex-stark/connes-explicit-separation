import Deprecated.Connes.Phase3Small.DeckAPaths
import Deprecated.Connes.Phase3Small.CrewGame
import Deprecated.Connes.Phase3Small.CrewReverse

namespace MIPStar.Connes.Phase3Small.DeckA
open Square Win Phase3Gap Crew Deck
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

theorem row7 : Works s 7 1 395 := by
  refine ⟨rfl,by decide,740,24,by decide,?_,move7 s⟩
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

theorem row33 : Works s 33 2 395 := by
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

theorem row39 : Works s 39 1 395 := by
  refine ⟨rfl,by decide,232,1,by decide,?_,move39 s⟩
  have h := Crew.both (c:=1) (g:=2) (c28_02 s) (c28_13 s) e39_02 e39_13
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem stage : Stage first second 395 := by
  intro d k T ε s x e
  have h : ∀ x, first x ≠ second x → x = 7 ∨ x = 33 ∨ x = 39 := by decide +kernel
  rcases h x e with rfl|rfl|rfl
  · exact ⟨1,row7 s⟩
  · exact ⟨2,row33 s⟩
  · exact ⟨1,row39 s⟩

end
end MIPStar.Connes.Phase3Small.DeckA
