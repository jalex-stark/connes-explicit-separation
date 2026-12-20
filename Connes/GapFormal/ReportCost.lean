import Connes.GapFormal.RemoteLeak
import Connes.GapFormal.ClaimBatch

/-! Dinur/paper/costweighted.tex eq:jointM. The operator I−B_h at a
fixed batch question, averaged over the slot and the private line draw. -/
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

/-- The batch measurement commutes with each local test outcome (eq:jointM). -/
def Apart := ∀ b x c, Commute (Q.E b) ((P x).E c)

/-- Joint projection onto a fixed digest and an inconsistent local readout (eq:jointM). -/
def err (b : Digest) (x : A) := wrong P (b ∘ r) x * Q.E b
/-- Total failure operator averaged over the local test given the digest (eq:jointM). -/
def penalty := ∑ b, mix p.w (err P r Q b)

omit [Fintype A] in
/-- Each inconsistent readout with a fixed digest is an orthogonal event (eq:jointM). -/
lemma err_orth (h : Apart P Q) (b : Digest) (x : A) : Orth (err P r Q b x) := by
  exact (wrong_orth P (b ∘ r) x).joint (HS.orth Q b)
    ((Commute.one_right _).sub_right (h b x (b (r x)))).symm.eq

/-- Summed failure mass gives the quadratic form of the penalty (eq:jointM). -/
lemma paid_sum (h : Apart P Q) :
    ∑ b, paid p P (b ∘ r) (Q.E b *ᵥ u) = ip u (penalty p P r Q *ᵥ u) := by
  have e (b : Digest) (x : A) : N₂ (wrong P (b ∘ r) x *ᵥ Q.E b *ᵥ u) =
      ip u (err P r Q b x *ᵥ u) := by
    rw [mulVec_mulVec]; exact (err_orth P r Q h b x).energy u
  simp only [paid,Draw.E,e,penalty,mix,sum_mulVec,ip_sum_r,smul_mulVec,ip_smul_r]

/-- The mean wrong vector stays in the selected digest block (eq:jointM). -/
lemma debit_block (h : Apart P Q) (b : Digest) :
    Q.E b *ᵥ debit p P (b ∘ r) (Q.E b *ᵥ u) = debit p P (b ∘ r) (Q.E b *ᵥ u) := by
  have e (x : A) := commute_apply (Q.E b *ᵥ u) (D:=Q.E b) (E:=wrong P (b ∘ r) x)
    ((Commute.one_right _).sub_right (h b x (b (r x))))
  simp only [debit,Draw.mean,mulVec_sum,Matrix.mulVec_smul,e,(HS.orth Q b).applied]

/-- Orthogonal digest blocks give the squared norm of the full penalty action (eq:jointM). -/
lemma debit_sum (h : Apart P Q) :
    ∑ b, N₂ (debit p P (b ∘ r) (Q.E b *ᵥ u)) = N₂ (penalty p P r Q *ᵥ u) := by
  rw [direct Q _ (debit_block p P u r Q h)]
  simp only [debit,Draw.mean,penalty,mix,sum_mulVec,smul_mulVec,mulVec_mulVec,err]

#print axioms err_orth
#print axioms paid_sum
#print axioms debit_sum
end Leakage
end MIPStar.GapFormal.ScalePrice
