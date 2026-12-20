import Connes.GapFormal.OrdinaryEvent

/-! Dinur/paper/costweighted.tex. Match the batch price with
the line versus twelve-digest disagreement in the actual protocol. -/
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
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable [Field F] [DecidableEq F] (e : Geometry F)
  (M : Instruments F ι) (N : Instruments F κ)
local notation "Pts" => (Draw.uniform (Point F))
local notation "U₁₂" => (Draw.uniform (Fin 12))

/-- Disagreement when the first player receives the line and the second a batch (sec:weighted). -/
def rawBatch := (e.batches.product (U₁₂)).E fun z =>
  (e.lines (e.atSlot z.1 z.2)).E fun w =>
    event v (M.line w) (N.batch z.1) (e.bad z.1 z.2)

/-- Read a single report slot after transport to the right factor (sec:weighted). -/
lemma remote_slot (Q : Projectors Digest κ) (i : Fin 12) (a : Seven) :
    (slotView ((BR).pvm Q) i).E a = (BR).op ((slotView Q i).E a) := by
  simp only [slotView,HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Actor.pvm,map_sum]
  refine sum_congr rfl fun d _ => ?_
  split <;> simp

omit [Field F] in
/-- Match one slot score to the line against digest disagreement (sec:weighted). -/
lemma one_batch (t : Batch F) (i : Fin 12) :
    N₂ v - ip v ((score ((AL).reader (scan e M)) (e.atSlot t i) (e.compress t i)
      (slotView ((BR).pvm (N.batch t)) i)) *ᵥ v) =
    (e.lines (e.atSlot t i)).E fun w => event v (M.line w) (N.batch t) (e.bad t i) := by
  simp only [score,sum_mulVec,ip_sum_r,Actor.mean_op,remote_slot,apart_pair]
  let z := e.atSlot t i
  have h (x : Point F) (a : F) (Y : Op κ) : pair v (((scan e M).M x).E a) Y =
      (e.lines x).E fun w => pair v (((scan e M).P x w).E a) Y := by
    simp only [Scan.M,Leakage.avg,pair_mix_l,Draw.E]; rfl
  simp only [h,← Draw.sum]
  rw [← (e.lines z).const (N₂ v),← Draw.sub]
  exact Draw.cong _ fun w => hashed_mismatch v (M.line w) (N.batch t) (e.scalar z)
    (e.compress t i) (fun d => d i)

open BatchView
variable (b : Codes.Bundle F) (s : Fin 18 ↪ F)

/-- The mean batch failure form equals the oriented disagreement (sec:weighted). -/
theorem batch_score :
    ip v ((((AL).reader (scan (b.geometry s) M)).miss b
      (fun t => (BR).pvm (N.batch t))) *ᵥ v) = rawBatch v (b.geometry s) M N := by
  rw [actual,sub_mulVec,one_mulVec,ip_sub_r,ip_self,m_ip,
    ← (draw b).const (N₂ v),← Draw.sub]
  exact Draw.cong _ fun a => one_batch v (b.geometry s) M N a.1 a.2

#print axioms one_batch
#print axioms batch_score
end Channel
end MIPStar.GapFormal.ScalePrice
