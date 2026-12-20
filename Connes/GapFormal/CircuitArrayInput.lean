import Connes.GapFormal.CircuitTuple

/-! costcircuit.tex. Independent arrays of input records over heterogeneous cell indices. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

namespace Input
variable {m n : ℕ} {A B : Type} (l : Input F A m) (r : Input F B n)
    {a b : Bank F X} {u : X → A} {v : X → B}

variable [Fintype I] {p : I → ℕ} (d : ∀ i, Input F A (p i))

/-- Combine independent input layouts of possibly different widths (sec:packing). -/
def array : Input F (I → A) (∑ i, p i) where
  bank := family fun i => (d i).bank.pull (fun x => x i)
  count := (count_family _).trans_le (sum_le_sum fun i _ => (d i).count)
  legal := by
    choose r h using fun i => (d i).legal
    let e (i : I) : (d i).bank.I → Σ k, (d k).bank.I := fun j => ⟨i,j⟩
    refine ⟨Rules.all (fun i => (r i).move (e i)),fun z => ?_⟩
    rw [Rules.all_iff]
    change (∀ i, (r i).Holds (z ∘ e i)) ↔ _
    simp_rw [h]
    constructor
    · intro k
      choose x t using k
      exact ⟨x,funext fun j => congrFun (t j.1) j.2⟩
    · rintro ⟨x,rfl⟩ i
      exact ⟨x i,rfl⟩

/-- Read an individual layout from the combined array (sec:packing). -/
lemma array_at {w : X → I → A} (h : (array d).Has a w) (i : I) :
    (d i).Has a (fun x => w x i) := by
  apply le_trans _ h
  exact ⟨fun j => (⟨i,j⟩ : Σ k, (d k).bank.I),fun _ => rfl⟩

/-- Repeat a fixed input layout over a finite index type (sec:packing). -/
def vec (I : Type) [Fintype I] (l : Input F A m) : Input F (I → A) (Fintype.card I * m) :=
  { array (p:=fun _ : I => m) (fun _ => l) with
    count := by simpa only [sum_const,card_univ,smul_eq_mul] using
      (array (p:=fun _ : I => m) (fun _ => l)).count }

/-- Read an individual entry from a repeated input layout (sec:packing). -/
lemma vec_at {w : X → I → A} (h : (vec I l).Has a w) (i : I) :
    l.Has a (fun x => w x i) := array_at (fun _ : I => l) h i

end Input
#print axioms Input.array
#print axioms Input.vec_at
end MIPStar.GapFormal.ScalePrice.Circuit
