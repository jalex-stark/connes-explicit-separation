import Connes.GapFormal.CircuitExtend

/-! costcircuit.tex. Parallel allocation over a finite index type. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]


variable [Fintype I] (d : I → Bank F X)

/-- Allocate the dependent union of a finite family of banks (sec:packing). -/
def family : Bank F X where
  I := Σ i, (d i).I
  val x j := (d j.1).val x j.2

omit [Field F] in
/-- The cell count of a family is the sum of the component counts (sec:packing). -/
lemma count_family : (family d).count = ∑ i, (d i).count := Fintype.card_sigma

omit [Field F] in
/-- Select any component from the family bank (sec:packing). -/
lemma included (i : I) : d i ≤ family d := ⟨fun j => (⟨i,j⟩ : Σ k, (d k).I),fun _ => rfl⟩

/-- Independent forced extensions assemble into a forced family (sec:packing). -/
lemma Pins.all {a : Bank F X} (h : ∀ i, Pins a (d i)) : Pins a (family d) := by
  choose r hr using h
  let p (i : I) : a.I ⊕ (d i).I → a.I ⊕ (family d).I :=
    Sum.map id (fun j => (⟨i,j⟩ : Σ k, (d k).I))
  refine ⟨Rules.all (fun i => (r i).move (p i)),fun x z hz => ?_⟩
  rw [Rules.all_iff]
  constructor
  · intro k
    funext j
    exact congrFun ((hr j.1 x (z ∘ p j.1) hz).mp (k j.1)) j.2
  intro k i
  exact (hr i x (z ∘ p i) hz).mpr (funext fun t => congrFun k ⟨i,t⟩)

#print axioms count_family
#print axioms Pins.all
end MIPStar.GapFormal.ScalePrice.Circuit
