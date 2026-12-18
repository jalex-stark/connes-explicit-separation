module

public import Connes.FiniteSpec

@[expose] public section
/-! Synchronous four-answer games on the disjoint union of both question sets. -/
namespace MIPStar.Connes.Sync

open Square
variable {n m : ℕ} (c : Board n m)

theorem choices_nodup (x : Fin n) : (c.choices x).Nodup := by
  have h : Function.Injective c.Y := Function.LeftInverse.injective c.colorY
  unfold Board.choices
  split
  · split
    · exact List.nodup_finRange _
    · simp [h.eq_iff]
  · exact List.nodup_dedup _

theorem samples_nodup : c.samples.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun x _ => (choices_nodup c x).map ?_,?_⟩
  · exact fun y z e => (Prod.mk.inj e).2
  · refine (List.nodup_finRange n).imp ?_
    intro x u h t ht hu
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨z,_,e⟩ := List.mem_map.mp hu
    exact h (Prod.mk.inj e).1.symm

abbrev Q (n m : ℕ) := Fin n ⊕ Fin m

def edges4 : List (Q n m × Q n m) :=
  c.samples.map fun t => (.inl t.1,.inr t.2)

def test4 : Q n m → Q n m → I → I → Bool
  | .inl x, .inr y, i, j => c.check x y i j
  | _, _, _, _ => true

end MIPStar.Connes.Sync
