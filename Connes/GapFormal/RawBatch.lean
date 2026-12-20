import Connes.GapFormal.RawWrong

/-! costfirst.tex and costweighted.tex eq:jointM. Average over arbitrary full reports. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


namespace Fault
variable (p : Draw A) (P : A → Projectors F ι) (u : ι → ℂ)

variable {T : Type} [Fintype T] [Nonempty T] (M : T → POVM F ι)
  (r : A → T) (Q : Projectors B ι) (f : T → B → F)
local notation "Par" => (Draw.uniform T)
/-- Require the full report to commute with every readout (eq:jointM). -/
def Apart := ∀ b x c, Commute (Q.E b) ((P x).E c)

/-- Joint projector for a fixed report and scalar error (eq:jointM). -/
def term (b : B) (x : A) := wrong P (fun x => f (r x) b) x * Q.E b
/-- Sum the mean error terms over the reported answers (eq:jointM). -/
def penalty := ∑ b, mix p.w (term P r Q f b)

omit [Fintype A] in
omit [Fintype T] [Nonempty T] in
/-- Each joint error term is an orthogonal projection (eq:jointM). -/
lemma err_orth (h : Apart P Q) (b : B) (x : A) : Orth (term P r Q f b x) := by
  exact (wrong_orth P (fun x => f (r x) b) x).joint (HS.orth Q b)
    ((Commute.one_right _).sub_right (h b x (f (r x) b))).symm.eq

omit [Fintype T] [Nonempty T] in
/-- Sum the fixed-report costs to obtain the failure form (eq:jointM). -/
lemma paid_sum (h : Apart P Q) :
    ∑ b, paid p P (fun x => f (r x) b) (Q.E b *ᵥ u) = ip u (penalty p P r Q f *ᵥ u) := by
  have e (b : B) (x : A) : N₂ (wrong P (fun x => f (r x) b) x *ᵥ Q.E b *ᵥ u) =
      ip u (term P r Q f b x *ᵥ u) := by
    rw [mulVec_mulVec]; exact (err_orth P r Q f h b x).energy u
  simp only [paid,Draw.E,e,penalty,mix,sum_mulVec,ip_sum_r,smul_mulVec,ip_smul_r]

omit [Fintype T] [Nonempty T] in
/-- Each mean error vector stays in its report block (eq:jointM). -/
lemma debit_block (h : Apart P Q) (b : B) :
    Q.E b *ᵥ debit p P (fun x => f (r x) b) (Q.E b *ᵥ u) =
      debit p P (fun x => f (r x) b) (Q.E b *ᵥ u) := by
  have e (x : A) := commute_apply (Q.E b *ᵥ u) (D:=Q.E b) (E:=wrong P (fun x => f (r x) b) x)
    ((Commute.one_right _).sub_right (h b x (f (r x) b)))
  simp only [debit,Draw.mean,mulVec_sum,Matrix.mulVec_smul,e,(HS.orth Q b).applied]

omit [Fintype T] [Nonempty T] in
/-- Orthogonality combines the mean error squares into one square (eq:jointM). -/
lemma debit_sum (h : Apart P Q) :
    ∑ b, N₂ (debit p P (fun x => f (r x) b) (Q.E b *ᵥ u)) = N₂ (penalty p P r Q f *ᵥ u) := by
  rw [Leakage.direct Q _ (debit_block p P u r Q f h)]
  simp only [debit,Draw.mean,penalty,mix,sum_mulVec,smul_mulVec,mulVec_mulVec,term]

#print axioms err_orth
#print axioms paid_sum
#print axioms debit_sum


/-- Sum out the commuting report to restore the original leakage (eq:jointM). -/
lemma erase_cost (h : Apart P Q) (g : ∀ b j c, Commute (Q.E b) ((M j).E c)) :
    ∑ b, cost p P (Q.E b *ᵥ u) M = cost p P u M := by
  simp only [cost,← Draw.sum]
  exact p.cong fun x => Draw.cong _ fun j => Leakage.erase _ _ _ Q
    (fun b => h b x) (fun b => g b j)

/-- Control raw leakage by the failure effect and its square (eq:jointM). -/
theorem upper (h : Apart P Q)
    (g : ∀ b j c, Commute (Q.E b) ((M j).E c))
    (hm : ∀ (b : B) v,
      (Par).E (fun j => ip v (v-(M j).E (f j b) *ᵥ v)) =
        paid p P (fun x => f (r x) b) v) :
    cost p P u M ≤ 5*ip u (penalty p P r Q f *ᵥ u) -
    4*N₂ (penalty p P r Q f *ᵥ u) := by
  rw [← erase_cost p P u M Q h g]
  refine (sum_le_sum fun b _ => claim p P (fun x => f (r x) b) (Q.E b *ᵥ u)
    M (fun i => f i b) (hm b)).trans_eq ?_
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,paid_sum p P u r Q f h,
    debit_sum p P u r Q f h]

#print axioms upper
end Fault
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
