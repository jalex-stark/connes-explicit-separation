module

public import Mathlib

@[expose] public section
/-! Two-satisfiability by linear extension of the order on reachable sets.
Simple paths are recorded with the finite set of their sources. -/
namespace MIPStar.Connes.Binary

open Relation

variable {L : Type*} {R : L → L → Prop} {i j k : L}

section Routes

variable [DecidableEq L]

/-- A path with distinct vertices. The terminal vertex is excluded from its source set. -/
inductive Route (R : L → L → Prop) (i : L) : L → Finset L → Prop
  | start : Route R i i ∅
  | push {j k S} : Route R i j S → R j k → k ≠ j → k ∉ S → Route R i k (insert j S)

variable {S : Finset L}

theorem Route.fresh (p : Route R i j S) : j ∉ S := by
  cases p with
  | start => simp
  | push _ _ h₁ h₂ => simpa only [Finset.mem_insert,not_or] using And.intro h₁ h₂

theorem Route.cut (p : Route R i j S) (hk : k ∈ S) : ∃ T, Route R i k T := by
  induction p with
  | start => simp at hk
  | push p _ _ _ ih =>
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact ⟨_,p⟩
    · exact ih h

/-- A reachable vertex can be reached while charging each source at most once. -/
theorem route (h : ReflTransGen R i j) : ∃ S, Route R i j S := by
  induction h with
  | refl => exact ⟨∅,.start⟩
  | @tail j k _ e ih =>
    obtain ⟨S,p⟩ := ih
    by_cases he : k = j
    · subst k
      exact ⟨S,p⟩
    by_cases hm : k ∈ S
    · exact p.cut hm
    · exact ⟨_,.push p e he hm⟩

end Routes

/-- Use the same linear extension for all vertices and their negations. -/
noncomputable def rank (R : L → L → Prop) (i : L) : LinearExtension (Set L) :=
  toLinearExtension {j | ReflTransGen R i j}

theorem rank_anti (h : R i j) : rank R j ≤ rank R i :=
  toLinearExtension.monotone (show {k | ReflTransGen R j k} ⊆
    {k | ReflTransGen R i k} from fun _ hk => (ReflTransGen.single h).trans hk)

/-- If every edge has its contrapositive and no literal is mutually reachable
with its complement, there is a truth assignment respecting every implication. -/
theorem assignment (bar : L → L) (hinv : Function.Involutive bar)
    (hrev : ∀ {i j}, R i j → R (bar j) (bar i))
    (good : ∀ i, ¬ (ReflTransGen R i (bar i) ∧ ReflTransGen R (bar i) i)) :
    ∃ t : L → Prop, (∀ i, t (bar i) ↔ ¬ t i) ∧ ∀ {i j}, R i j → t i → t j := by
  have hn (i : L) : rank R i ≠ rank R (bar i) := by
    intro he
    change {j | ReflTransGen R i j} = {j | ReflTransGen R (bar i) j} at he
    apply good i
    constructor
    · change bar i ∈ {j | ReflTransGen R i j}
      rw [he]
      exact ReflTransGen.refl
    · change i ∈ {j | ReflTransGen R (bar i) j}
      rw [← he]
      exact ReflTransGen.refl
  refine ⟨fun i => rank R i < rank R (bar i),?_,?_⟩
  · intro i
    dsimp only
    rw [hinv i,not_lt]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (hn i).symm⟩
  · intro i j e h
    exact (lt_of_le_of_lt (rank_anti e) h).trans_le (rank_anti (hrev e))

#print axioms route
#print axioms assignment

end MIPStar.Connes.Binary
