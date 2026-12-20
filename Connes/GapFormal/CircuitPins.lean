import Connes.GapFormal.CircuitRules

/-! costpacked.tex. Exact descriptions of raw and dependent cells. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]


/-- A complete local equation system for the image of a bank (sec:packed). -/
def Legal (a : Bank F X) :=
  ∃ r : Rules F a.I a.I, ∀ z, r.Holds z ↔ ∃ x, z = a.val x

/-- Given the values on the first bank, the equations force the second bank exactly. An honest
extension always satisfies them (sec:packed). -/
def Pins (a b : Bank F X) :=
  ∃ r : Rules F (a.I ⊕ b.I) b.I, ∀ x z,
    z ∘ Sum.inl = a.val x → (r.Holds z ↔ z ∘ Sum.inr = b.val x)

variable {a b c : Bank F X} {f g : X → F}

omit [Field F] in
/-- Split a vector equality on a disjoint union into its two restrictions (sec:packed). -/
lemma joined_iff (y : I → F) (z : J → F) (v : I ⊕ J → F) :
    v = Sum.elim y z ↔ v ∘ Sum.inl = y ∧ v ∘ Sum.inr = z := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨l,r⟩
    funext i
    cases i with
    | inl i => exact congrFun l i
    | inr i => exact congrFun r i

/-- Extending a legal bank by uniquely forced data preserves legality (sec:packed). -/
lemma Legal.extend (h : Legal a) (k : Pins a b) : Legal (a.join b) := by
  obtain ⟨r,u⟩ := h
  obtain ⟨s,v⟩ := k
  refine ⟨(r.move Sum.inl).both s, fun z => ?_⟩
  rw [Rules.both_iff]
  change r.Holds (z ∘ Sum.inl) ∧ _ ↔ ∃ x, z = Sum.elim (a.val x) (b.val x)
  rw [u]
  constructor
  · rintro ⟨⟨x,l⟩,e⟩
    exact ⟨x,(joined_iff ..).mpr ⟨l,(v x z l).mp e⟩⟩
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x,rfl⟩,(v x _ rfl).mpr rfl⟩

/-- A bank realizing every assignment needs no nontrivial constraints (sec:packed). -/
lemma Legal.free (h : Function.Surjective a.val) : Legal a :=
  ⟨Rules.blank,fun z => ⟨fun _ => (h z).imp fun _ k => k.symm,fun _ _ _ => rfl⟩⟩

#print axioms Legal.extend
#print axioms Legal.free
end MIPStar.GapFormal.ScalePrice.Circuit
