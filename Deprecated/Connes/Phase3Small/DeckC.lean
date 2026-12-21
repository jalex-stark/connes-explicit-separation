import Deprecated.Connes.Phase3Small.DeckCPaths
import Deprecated.Connes.Phase3Small.CrewGame
import Deprecated.Connes.Phase3Small.CrewReverse

namespace MIPStar.Connes.Phase3Small.DeckC
open Square Win Phase3Gap Crew Deck
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt (page third) T ε)

theorem move16 : Moves s 16 2 84 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 16, spare third 16 y = true → y = 4 ∨ y = 23 := by decide +kernel
  rcases l y t r with rfl|rfl
  · have w : ∀ a b, table.check 16 4 a b = false → OnSide 0 1 ((page third).color 4) (side ((page third).col 4) b) ∨ OnSide 2 3 ((page third).color 4) (side ((page third).col 4) b) := by decide
    rw [target,if_neg (by decide)]
    rcases w a b z with f|f
    · exact ⟨_,rotate (c:=2) (c4_01 s) e34_01 (by decide) f 84 (by decide)⟩
    · exact ⟨_,rotate (c:=2) (c4_23 s) e34_23 (by decide) f 84 (by decide)⟩
  · rw [target,if_pos (show table.color 23 = 2 from rfl)]
    exact ⟨_,(horizontal s 2 23 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

theorem row16 : Works s 16 2 121 := by
  refine ⟨rfl,by decide,72,84,by decide,?_,move16 s⟩
  have h := Crew.both (c:=2) (g:=1) (Lane.first s 1 0 3) (Lane.first s 1 1 2) e16_03 e16_12
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem move41 : Moves s 41 1 1 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 41, spare third 41 y = true → y = 16 := by decide +kernel
  rcases l y t r with rfl
  · rw [target,if_pos (show table.color 16 = 1 from rfl)]
    exact ⟨_,(reversed s 1 16 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

theorem row41 : Works s 41 1 121 := by
  refine ⟨rfl,by decide,224,1,by decide,?_,move41 s⟩
  have h := Crew.both (c:=1) (g:=2) (c30_02 s) (c30_13 s) e41_02 e41_13
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem stage : Stage third fourth 121 := by
  intro d k T ε s x e
  have h : ∀ x, third x ≠ fourth x → x = 16 ∨ x = 41 := by decide +kernel
  rcases h x e with rfl|rfl
  · exact ⟨2,row16 s⟩
  · exact ⟨1,row41 s⟩

end
end MIPStar.Connes.Phase3Small.DeckC
