import Connes.GapFormal.ReportCost

/-! Dinur/paper/costreuse.tex. Sum out the report PVM in the improved operator numerator of
costweighted.tex, eq:jointM. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Leakage
open Wire Hash
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] (p : Draw A) (P : A → Projectors Seven ι)
  (u : ι → ℂ)

local notation "U₁₂" => (Draw.uniform (Fin 12))
variable (M : Fin 12 → POVM Seven ι) (r : A → Fin 12)
variable (Q : Projectors Digest ι)

/-- Summing over the commuting report projectors recovers the full bill (eq:jointM). -/
lemma erase_bill (h : Apart P Q)
    (g : ∀ b j c, Commute (Q.E b) ((M j).E c)) :
    ∑ b, bill p P (Q.E b *ᵥ u) M r = bill p P u M r := by
  simp only [bill,← Draw.sum]
  refine p.cong fun x => Draw.cong _ fun j => ?_
  by_cases e : r x = j
  · simp only [if_pos e,sum_const_zero]
  simp only [if_neg e]
  exact erase _ _ _ Q (fun b => h b x) (fun b => g b j)

/-- The conditional private choices may depend on the sampled slot (eq:jointM). -/
theorem upper (h : Apart P Q)
    (g : ∀ b j c, Commute (Q.E b) ((M j).E c))
    (hm : ∀ (b : Digest) v,
      (U₁₂).E (fun j => ip v (v-(M j).E (b j) *ᵥ v)) = paid p P (b ∘ r) v) :
    bill p P u M r ≤ numerator*ip u (penalty p P r Q *ᵥ u) -
    4*N₂ (penalty p P r Q *ᵥ u) := by
  rw [← erase_bill p P u M r Q h g]
  refine (sum_le_sum fun b _ => claim p P (b ∘ r) (Q.E b *ᵥ u) M b r (hm b)).trans_eq ?_
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,paid_sum p P u r Q h,
    debit_sum p P u r Q h]

#print axioms upper
end Leakage
end MIPStar.GapFormal.ScalePrice
