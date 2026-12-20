import Connes.GapFormal.ArcPair

/-! costfirst.tex. Recover an ordinary strategy at both independent old addresses. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open Stage
variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)

open Wide (V Answer Lines through readAt Outcome)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)

open BridgeHybrid

variable (u : ι × κ → ℂ)
  (P : Addr F → Projectors (Outcome F) ι) (Q : Addr F → Projectors (Outcome F) κ)
local notation "Pairs" => (Draw.uniform (First.Pair F))
local notation "Addresses" => (Draw.uniform (Addr F))

set_option maxRecDepth 4096
omit [CharP F 2] in
/-- Average the original game over two independent uniform addresses (sec:intermediate). -/
lemma pair_avg (v : Addr F → Addr F → ℝ) :
    avg (original e) v = (Pairs).E (fun p => v p.1 p.2) := by
  have h : Power.Free (original e) := Power.uniform _
  unfold Power.Free at h
  rw [Wire.uniform_prod]
  simp only [avg,h,Draw.E,Finset.mul_sum,mul_assoc]

/-- Rejection cost of the recovered records at a fixed pair of addresses (sec:intermediate). -/
def outdated (p : First.Pair F) := event u (P p.1) (Q p.2) (old r e p)

/-- Apply the original finite-value bound to the recovered strategy (sec:intermediate). -/
theorem old_gap (q : Fintype.card F = 2^18) :
    999/1000*N₂ u ≤ (Pairs).E (outdated r e u P Q) := by
  have ht : (original e).total ≠ 0 := by
    unfold original Power.powered Power.game
    rw [free_total]
    norm_num
  have h := common_loss (original e) ht (δ:=999/1000)
    ((First.loss e q).trans (by norm_num))
    (fun x => group (P x) (recover r e)) (fun y => group (Q y) (recover r e)) u
  simpa only [GapFormal.loss,pair_avg,event_group,outdated,old] using h

#print axioms old_gap
end MIPStar.GapFormal.ScalePrice.First.Arc
