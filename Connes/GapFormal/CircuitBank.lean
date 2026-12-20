import Connes.GapFormal.CircuitRows

/-! costcircuit.tex. Cells as functions of the raw input. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]


/-- Correct values at all cells, before imposing any equations (sec:packing). -/
structure Bank (F X : Type) where
  I : Type
  [finite : Fintype I]
  val : X → I → F

attribute [instance] Bank.finite

namespace Bank
variable (a b : Bank F X)

/-- Number of field cells used by a bank (sec:packing). -/
def count := Fintype.card a.I

/-- Correct values can be read off another bank by reindexing (sec:packing). -/
instance : LE (Bank F X) := ⟨fun u v => ∃ p : u.I → v.I, ∀ x, v.val x ∘ p = u.val x⟩

/-- Order banks by the ability to select every cell of the smaller one (sec:packing). -/
instance : Preorder (Bank F X) where
  le_refl _ := ⟨id,fun _ => rfl⟩
  le_trans _ _ _ h k := by
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact ⟨q ∘ p,fun x => by rw [← Function.comp_assoc,hq,hp]⟩

/-- Store two banks on disjoint sets of indices (sec:packing). -/
def join : Bank F X where
  I := a.I ⊕ b.I
  val x := Sum.elim (a.val x) (b.val x)

omit [Field F] in
/-- Select the first bank from a joined bank (sec:packing). -/
lemma left : a ≤ a.join b := ⟨Sum.inl,fun _ => rfl⟩
omit [Field F] in
/-- Select the second bank from a joined bank (sec:packing). -/
lemma right : b ≤ a.join b := ⟨Sum.inr,fun _ => rfl⟩

omit [Field F] in
/-- A bank containing both families also contains their join (sec:packing). -/
lemma joined {a b c : Bank F X} (k : a ≤ c) (l : b ≤ c) : a.join b ≤ c := by
  obtain ⟨p,hp⟩ := k
  obtain ⟨q,hq⟩ := l
  refine ⟨Sum.elim p q,fun x => ?_⟩
  funext i
  cases i with
  | inl i => exact congrFun (hp x) i
  | inr i => exact congrFun (hq x) i

omit [Field F] in
/-- Joining banks adds their cell counts (sec:packing). -/
lemma count_join : (a.join b).count = a.count + b.count :=
  Fintype.card_sum

end Bank
#print axioms Bank.joined
#print axioms Bank.count_join
end MIPStar.GapFormal.ScalePrice.Circuit
