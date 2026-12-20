import Connes.GapFormal.MatrixMean
/-! Dinur/paper/costweighted.tex. The wrong effect I−B_h is
a contraction, even at a fixed batch question. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] (p : Draw A) (P : A → Projectors Seven ι)
  (r : A → Fin 12) (R : Projectors Digest ι)

/-- Report failure is a positive effect (sec:weighted). -/
lemma penalty_nn (h : Apart P R) : 0 ≤ penalty p P r R := by
  refine sum_nonneg fun b _ => mix_nn p.pos _ fun x => ?_
  have e := err_orth P r R h b x
  exact (HS.gram_nn (err P r R b x)).trans_eq (by rw [e.star,e.sq])

/-- Report failure is at most the identity (sec:weighted). -/
lemma penalty_le (h : Apart P R) : penalty p P r R ≤ 1 := by
  apply form_le (penalty_nn p P r R h).posSemidef.isHermitian.eq conjTranspose_one
  intro u
  rw [one_mulVec,ip_self,← paid_sum p P u r R h,← resolve R u]
  refine sum_le_sum fun b _ => ?_
  calc
    _ ≤ p.E (fun _ => N₂ (R.E b *ᵥ u)) := by
      exact p.mono fun x => (wrong_orth P (b ∘ r) x).contract _
    _ = _ := p.const _

variable [Field F] (S : Scan F ι) (u : ι → ℂ)
  (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)
local notation "Pts" => (Draw.uniform (Point F))

open Curve

/-- The hidden line readout and the report commute at each batch (sec:weighted). -/
lemma part_free {t : Batch F} (h : S.free (Q t)) :
    Apart (S.firstP (member b.slots t) (b.hash t.2.2)) (Q t) :=
  fun d x c => coarse_comm _ _ (h d _ x.2) c

/-- Mean batch failure is positive (sec:weighted). -/
lemma miss_nn (h : ∀ t, S.free (Q t)) : 0 ≤ S.miss b Q := by
  unfold Scan.miss
  refine mix_nn (bunch F b.law).pos _ fun t => ?_
  unfold Scan.missAt Scan.loss
  exact penalty_nn (S.hidden (member b.slots t))
    (S.firstP (member b.slots t) (b.hash t.2.2)) Prod.fst (Q t) (part_free S b Q (h t))

/-- Mean batch failure is at most the identity (sec:weighted). -/
lemma miss_le (h : ∀ t, S.free (Q t)) : S.miss b Q ≤ 1 := by
  unfold Scan.miss
  refine mix_le (bunch F b.law).pos (bunch F b.law).total _ fun t => ?_
  unfold Scan.missAt Scan.loss
  exact penalty_le (S.hidden (member b.slots t))
    (S.firstP (member b.slots t) (b.hash t.2.2)) Prod.fst (Q t) (part_free S b Q (h t))

#print axioms penalty_nn
#print axioms penalty_le
#print axioms miss_nn
#print axioms miss_le
end Channel
end MIPStar.GapFormal.ScalePrice
