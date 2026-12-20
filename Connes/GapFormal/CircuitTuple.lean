import Connes.GapFormal.CircuitCoordinates

/-! costcircuit.tex. Two independent inputs with different layouts. -/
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

/-- Combine independent input layouts with additive cell budgets (sec:packing). -/
def prod : Input F (A × B) (m+n) where
  bank := (l.bank.pull Prod.fst).join (r.bank.pull Prod.snd)
  count := (Bank.count_join ..).trans_le (Nat.add_le_add l.count r.count)
  legal := by
    obtain ⟨p,h⟩ := l.legal
    obtain ⟨q,k⟩ := r.legal
    refine ⟨(p.move Sum.inl).both (q.move Sum.inr),fun z => ?_⟩
    rw [Rules.both_iff]
    change p.Holds (z ∘ Sum.inl) ∧ q.Holds (z ∘ Sum.inr) ↔ _
    rw [h,k]
    constructor
    · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
      exact ⟨(x,y),(joined_iff ..).mpr ⟨hx,hy⟩⟩
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x.1,rfl⟩,⟨x.2,rfl⟩⟩

variable {l r}

/-- Recover the first input layout from a pair (sec:packing). -/
lemma Has.fst {w : X → A × B} (h : (l.prod r).Has a w) :
    l.Has a (fun x => (w x).1) :=
  le_trans (show l.bank.pull (fun x => (w x).1) ≤ (l.prod r).bank.pull w from
    ⟨Sum.inl,fun _ => rfl⟩) h

/-- Recover the second input layout from a pair (sec:packing). -/
lemma Has.snd {w : X → A × B} (h : (l.prod r).Has a w) :
    r.Has a (fun x => (w x).2) :=
  le_trans (show r.bank.pull (fun x => (w x).2) ≤ (l.prod r).bank.pull w from
    ⟨Sum.inr,fun _ => rfl⟩) h

/-- Preserve access to an input layout after enlargement (sec:packing). -/
lemma Has.mono (h : l.Has a u) (k : a ≤ b) : l.Has b u := le_trans h k

end Input
#print axioms Input.prod
#print axioms Input.Has.fst
end MIPStar.GapFormal.ScalePrice.Circuit
