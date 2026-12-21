import Deprecated.Connes.Phase3Small.DeckDPaths
import Deprecated.Connes.Phase3Small.CrewGame
import Deprecated.Connes.Phase3Small.CrewReverse

namespace MIPStar.Connes.Phase3Small.DeckD
open Square Win Phase3Gap Crew Deck
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt (page fourth) T ε)

theorem move46 : Moves s 46 0 1 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 46, spare fourth 46 y = true → y = 4 ∨ y = 7 := by decide +kernel
  rcases l y t r with rfl|rfl
  · rw [target,if_pos (show table.color 4 = 0 from rfl)]
    exact ⟨_,(horizontal s 0 4 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩
  · rw [target,if_pos (show table.color 7 = 0 from rfl)]
    exact ⟨_,(horizontal s 0 7 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

theorem row46 : Works s 46 0 298 := by
  refine ⟨rfl,by decide,592,1,by decide,?_,move46 s⟩
  have h := Crew.both (c:=0) (g:=2) (c29_02 s) (c29_13 s) e46_02 e46_13
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem stage : Stage fourth fifth 298 := by
  intro d k T ε s x e
  have h : ∀ x, fourth x ≠ fifth x → x = 46 := by decide +kernel
  rcases h x e with rfl
  · exact ⟨0,row46 s⟩

end
end MIPStar.Connes.Phase3Small.DeckD
