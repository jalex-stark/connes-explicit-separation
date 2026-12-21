import Deprecated.Connes.Phase3Small.DoryMorePaths
import Deprecated.Connes.Phase3Small.CrewGame
import Deprecated.Connes.Phase3Small.CrewReverse

namespace MIPStar.Connes.Phase3Small.DoryMore
open Square Win Phase3Gap Crew Oar
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt (page first) T ε)

variable (safe : Safe s)

theorem move43 : Moves s 43 2 64 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 43, spare first 43 y = true → y = 11 ∨ y = 30 := by decide +kernel
  rcases l y t r with rfl|rfl
  · have w : ∀ a b, table.check 43 11 a b = false → OnSide 2 3 ((page first).color 11) (side ((page first).col 11) b) ∨ OnSide 0 1 ((page first).color 11) (side ((page first).col 11) b) := by decide
    rw [target,if_neg (by decide)]
    rcases w a b z with f|f
    · exact ⟨_,rotate (c:=2) (c11_23 s) e11_23 (by decide) f 64 (by decide)⟩
    · exact ⟨_,rotate (c:=2) (c11_01 s) e11_01 (by decide) f 64 (by decide)⟩
  · rw [target,if_pos (show table.color 30 = 2 from rfl)]
    exact ⟨_,(horizontal s 2 30 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

include safe in
theorem row43 : Works s 43 2 3266 := by
  refine ⟨rfl,by decide,5540,64,by decide,?_,move43 s⟩
  have h := Crew.both (c:=2) (g:=1) (c18_03 s safe) (c18_12 s safe) e43_03 e43_12
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem move41 : Moves s 41 2 1 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 41, spare first 41 y = true → y = 30 := by decide +kernel
  rcases l y t r with rfl
  · rw [target,if_pos (show table.color 30 = 2 from rfl)]
    exact ⟨_,(horizontal s 2 30 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

include safe in
theorem row41 : Works s 41 2 3266 := by
  refine ⟨rfl,by decide,5048,1,by decide,?_,move41 s⟩
  have h := Crew.both (c:=2) (g:=1) (c16_03 s safe) (c16_12 s safe) e41_03 e41_12
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

include safe in
theorem move16 : Moves s 16 2 3212 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 16, spare first 16 y = true → y = 4 ∨ y = 23 := by decide +kernel
  rcases l y t r with rfl|rfl
  · have w : ∀ a b, table.check 16 4 a b = false → OnSide 0 1 ((page first).color 4) (side ((page first).col 4) b) ∨ OnSide 2 3 ((page first).color 4) (side ((page first).col 4) b) := by decide
    rw [target,if_neg (by decide)]
    rcases w a b z with f|f
    · exact ⟨_,rotate (c:=2) (c4_01 s safe) e46_01 (by decide) f 3212 (by decide)⟩
    · exact ⟨_,rotate (c:=2) (c4_23 s safe) e47_23 (by decide) f 3212 (by decide)⟩
  · rw [target,if_pos (show table.color 23 = 2 from rfl)]
    exact ⟨_,(horizontal s 2 23 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

include safe in
theorem row16 : Works s 16 2 3266 := by
  refine ⟨rfl,by decide,72,3212,by decide,?_,move16 s safe⟩
  have h := Crew.both (c:=2) (g:=1) (Lane.first s 1 0 3) (Lane.first s 1 1 2) e16_03 e16_12
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem move46 : Moves s 46 2 1 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 46, spare first 46 y = true → y = 29 := by decide +kernel
  rcases l y t r with rfl
  · rw [target,if_pos (show table.color 29 = 2 from rfl)]
    exact ⟨_,(horizontal s 2 29 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

include safe in
theorem row46 : Works s 46 2 3266 := by
  refine ⟨rfl,by decide,6528,1,by decide,?_,move46 s⟩
  have h := Crew.both (c:=2) (g:=0) (c4_01 s safe) (c7_23 s) e46_01 e46_23
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem move47 : Moves s 47 2 1 := by
  intro y t r a b z
  have l : ∀ y ∈ table.choices 47, spare first 47 y = true → y = 29 := by decide +kernel
  rcases l y t r with rfl
  · rw [target,if_pos (show table.color 29 = 2 from rfl)]
    exact ⟨_,(horizontal s 2 29 b rfl (by decide)).mono (by push_cast; linarith only [s.pos])⟩

include safe in
theorem row47 : Works s 47 2 3266 := by
  refine ⟨rfl,by decide,6448,1,by decide,?_,move47 s⟩
  have h := Crew.both (c:=2) (g:=0) (Lane.first s 0 0 1) (c4_23 s safe) e47_01 e47_23
    rfl rfl (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem stage : Moor.Stage first done 3266 := by
  intro d k T ε s safe x e
  by_cases m : first x = Moor.remain x
  · have e' : Moor.remain x ≠ done x := m ▸ e
    have h : ∀ x, Moor.remain x ≠ done x → x = 43 ∨ x = 41 ∨ x = 16 ∨ x = 46 ∨ x = 47 := by decide +kernel
    rcases h x e' with rfl|rfl|rfl|rfl|rfl
    · exact ⟨2,row43 s safe⟩
    · exact ⟨2,row41 s safe⟩
    · exact ⟨2,row16 s safe⟩
    · exact ⟨2,row46 s safe⟩
    · exact ⟨2,row47 s safe⟩
  · obtain ⟨c, r, r', i, j, z, p, q⟩ := Moor.first_stage s safe x m
    exact ⟨c,r,r',i,j,by omega,p,q⟩

end
end MIPStar.Connes.Phase3Small.DoryMore
