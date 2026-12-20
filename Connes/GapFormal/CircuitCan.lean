import Connes.GapFormal.CircuitFamily

/-! costcircuit.tex. Costed constructions with reusable outputs. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]


/-- Spend at most n additional cells to expose the observations P. Both old and new cells remain
available in larger circuits (sec:packing). -/
def Can (a : Bank F X) (n : ℕ) (P : Bank F X → Prop) :=
  ∃ b : Bank F X, Pins a b ∧ b.count ≤ n ∧ ∀ c, a ≤ c → b ≤ c → P c

variable {a b c : Bank F X} {f g : X → F}
variable {m n : ℕ} {P Q : Bank F X → Prop}

namespace Can

/-- Increase a storage allowance without losing the construction (sec:packing). -/
lemma cost (h : Can a m P) (k : m ≤ n) : Can a n P := by
  obtain ⟨b,r,l,t⟩ := h
  exact ⟨b,r,l.trans k,t⟩

/-- Weaken the required output property by implication (sec:packing). -/
lemma map (h : Can a n P) (k : ∀ b, a ≤ b → P b → Q b) : Can a n Q := by
  obtain ⟨b,r,l,t⟩ := h
  exact ⟨b,r,l,fun c u v => k c u (t c u v)⟩

/-- Reuse the construction from a bank containing the original cells (sec:packing). -/
lemma larger (h : Can a n P) (k : a ≤ b) : Can b n P := by
  obtain ⟨c,r,l,t⟩ := h
  exact ⟨c,r.larger k,l,fun d u v => t d (k.trans u) v⟩

/-- Obtain an already available property with zero extra storage (sec:packing). -/
lemma pure (h : ∀ b, a ≤ b → P b) : Can a 0 P := by
  let b : Bank F X := ⟨Empty,fun _ i => i.elim⟩
  refine ⟨b,⟨Rules.blank,fun _ _ _ => ?_⟩,?_,fun c k _ => h c k⟩
  · exact ⟨fun _ => funext fun i => Empty.elim i,fun _ _ _ => rfl⟩
  · simp [Bank.count,b]

/-- Compose two constructions with additive storage allowances (sec:packing). -/
lemma seq (h : Can a m P) (k : ∀ b, a ≤ b → P b → Can b n Q) : Can a (m+n) Q := by
  obtain ⟨b,r,l,t⟩ := h
  obtain ⟨c,s,g,f⟩ := k (a.join b) (Bank.left ..) (t _ (Bank.left ..) (Bank.right ..))
  refine ⟨b.join c,r.seq s,?_,fun z u v => ?_⟩
  · rw [Bank.count_join]
    exact Nat.add_le_add l g
  · exact f z (Bank.joined u ((Bank.left ..).trans v)) ((Bank.right ..).trans v)

end Can
#print axioms Can.larger
#print axioms Can.seq
end MIPStar.GapFormal.ScalePrice.Circuit
