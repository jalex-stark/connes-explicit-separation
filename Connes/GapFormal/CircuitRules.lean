import Connes.GapFormal.CircuitArray

/-! costpacked.tex. Three local discrepancies per allocated field. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]


/-- The two equations and one legality row. The input cell index may also include earlier cells
for which no new residuals are charged (sec:packed). -/
structure Rules (F I T : Type) [Field F] where
  err : T → Fin 3 → (I → F) → F
  safe : ∀ t k, Formula (err t k)

namespace Rules
variable {R S T : Type} (r : Rules F I R)

/-- Require all local discrepancy equations to vanish (sec:packed). -/
def Holds (v : I → F) := ∀ t k, r.err t k v = 0

/-- Transport local equations to a new indexing of their inputs (sec:packed). -/
def move (p : I → J) : Rules F J R where
  err t k v := r.err t k (v ∘ p)
  safe t k := (r.safe t k).reindex p

/-- Combine two collections of equations on the same cells (sec:packed). -/
def both (s : Rules F I S) : Rules F I (R ⊕ S) where
  err := Sum.elim r.err s.err
  safe t k := by
    cases t with
    | inl i => exact r.safe i k
    | inr i => exact s.safe i k

/-- The combined equations enforce both original collections (sec:packed). -/
lemma both_iff (s : Rules F I S) (v : I → F) :
    (r.both s).Holds v ↔ r.Holds v ∧ s.Holds v := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩
  · rintro ⟨h,k⟩ (i|j)
    · exact h i
    · exact k j

/-- Assemble a dependent family of local equation systems (sec:packed). -/
def all {P : T → Type} (f : ∀ t, Rules F I (P t)) : Rules F I (Σ t, P t) where
  err j := (f j.1).err j.2
  safe j := (f j.1).safe j.2

/-- The assembled system holds exactly when every component holds (sec:packed). -/
lemma all_iff {P : T → Type} (f : ∀ t, Rules F I (P t)) (v : I → F) :
    (all f).Holds v ↔ ∀ t, (f t).Holds v :=
  ⟨fun h t i => h ⟨t,i⟩,fun h j => h j.1 j.2⟩

/-- Use identically zero tests for unrestricted entries (sec:packed). -/
def blank : Rules F I R where
  err _ _ _ := 0
  safe _ _ := Formula.const 0

end Rules
#print axioms Rules.move
#print axioms Rules.both_iff
#print axioms Rules.all_iff
end MIPStar.GapFormal.ScalePrice.Circuit
