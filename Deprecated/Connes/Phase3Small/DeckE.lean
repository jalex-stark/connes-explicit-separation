import Deprecated.Connes.Phase3Small.DeckEPaths
import Deprecated.Connes.Phase3Small.CrewGame
import Deprecated.Connes.Phase3Small.CrewReverse

namespace MIPStar.Connes.Phase3Small.DeckE
open Square Win Phase3Gap Crew Deck
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt (page fifth) T ε)

theorem move10 : Moves s 10 2 24 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 10, spare fifth 10 y = true → y = 1 ∨ y = 25 := by decide +kernel
  rcases l y t r with rfl|rfl
  · have w : ∀ a b, table.check 10 1 a b = false → OnSide 1 2 ((page fifth).color 1) (side ((page fifth).col 1) b) ∨ OnSide 0 3 ((page fifth).color 1) (side ((page fifth).col 1) b) := by decide
    rw [target,if_neg (by decide)]
    rcases w a b z with f|f
    · exact ⟨_,rotate (c:=2) (Lane.first s 1 1 2) e3_12 (by decide) f 24 (by decide)⟩
    · exact ⟨_,rotate (c:=2) (Lane.first s 1 0 3) e3_03 (by decide) f 24 (by decide)⟩
  · rw [target,if_pos (show table.color 25 = 2 from rfl)]
    exact ⟨_,(horizontal s 2 25 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

theorem row10 : Works s 10 2 579 := by
  refine ⟨rfl,by decide,1108,24,by decide,?_,move10 s⟩
  have h := Crew.both (c:=2) (g:=0) (c7_01 s) (c7_23 s) e10_01 e10_23
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem stage : Stage fifth done 579 := by
  intro d k T ε s x e
  have h : ∀ x, fifth x ≠ done x → x = 10 := by decide +kernel
  rcases h x e with rfl
  · exact ⟨2,row10 s⟩

end
end MIPStar.Connes.Phase3Small.DeckE
