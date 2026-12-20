import Connes.GapFormal.CircuitCan

/-! costcircuit.tex. Parallel builds with shared inputs use additive storage. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

variable {a b c : Bank F X} {f g : X → F}
variable {m n : ℕ} {P Q : Bank F X → Prop}

namespace Can

/-- Build two outputs in parallel with a common input (sec:packing). -/
lemma pair (h : Can a m P) (k : Can a n Q) : Can a (m+n) (fun b => P b ∧ Q b) := by
  obtain ⟨b,r,l,t⟩ := h
  obtain ⟨c,s,g,f⟩ := k
  refine ⟨b.join c,r.parallel s,?_,fun z u v =>
    ⟨t z u ((Bank.left ..).trans v),f z u ((Bank.right ..).trans v)⟩⟩
  rw [Bank.count_join]
  exact Nat.add_le_add l g

variable [Fintype I] {R : I → Bank F X → Prop}

/-- Combine indexed builds with their individual cell budgets (sec:packing). -/
lemma all {p : I → ℕ} (h : ∀ i, Can a (p i) (R i)) :
    Can a (∑ i, p i) (fun b => ∀ i, R i b) := by
  choose d hd k t using h
  refine ⟨family d,Pins.all d hd,?_,fun b u v i => t i b u ((included d i).trans v)⟩
  rw [count_family]
  exact sum_le_sum fun i _ => k i

/-- Combine equal-cost builds using the size of the index type (sec:packing). -/
lemma each (h : ∀ i, Can a n (R i)) :
    Can a (Fintype.card I * n) (fun b => ∀ i, R i b) := by
  simpa only [sum_const,card_univ,smul_eq_mul] using all (p:=fun _ => n) h

/-- Realize a bounded construction as a legal extension of the input bank (sec:packing). -/
lemma run (h : Can a n P) (ha : Legal a) :
    ∃ b, Legal b ∧ b.count ≤ a.count + n ∧ a ≤ b ∧ P b := by
  obtain ⟨b,r,l,t⟩ := h
  exact ⟨a.join b,ha.extend r,(Bank.count_join a b).trans_le (Nat.add_le_add_left l _),
    Bank.left ..,t _ (Bank.left ..) (Bank.right ..)⟩

end Can
#print axioms Can.pair
#print axioms Can.each
#print axioms Can.run
end MIPStar.GapFormal.ScalePrice.Circuit
