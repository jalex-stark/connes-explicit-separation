import Connes.GapFormal.MatchEvent

/-! Dinur/paper/costdecode.tex and costenergy.tex. The QStrategy
line measurements give the primary scan by deterministic coarsening. -/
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

/-- Build the primary point readout by evaluating a line answer (sec:label). -/
def scan : Scan F ι where
  lines := e.lines
  P z w := HS.coarse (M.line w) (e.scalar z)

/-- Ordinary loss operator on the joint system (sec:label). -/
def mainLoss := ordinary ((AL).reader (scan e M)) ((BR).reader (scan e N))

omit [Field F] [DecidableEq F] in
/-- Pairing the point means averages over independent private lines (sec:label). -/
lemma mean_pair (S : Scan F ι) (H : Scan F κ) (x : Point F) (a : F) :
    pair v ((S.M x).E a) ((H.M x).E a) = (S.lines x).E fun w => (H.lines x).E fun t =>
    pair v ((S.P x w).E a) ((H.P x t).E a) := by
  unfold Scan.M Leakage.avg
  simp only [pair_mix_l]
  simp only [pair_mix_r,Draw.E]

/-- The ordinary loss form equals the actual point disagreement (sec:label). -/
theorem primary_score :
    ip v (mainLoss e M N *ᵥ v) = e.rawP M N v := by
  rw [mainLoss,ordinary,sub_mulVec,one_mulVec,ip_sub_r,ip_self,valueOp,m_ip]
  have h : N₂ v = (Pts).E (fun _ => N₂ v) := ((Pts).const _).symm
  rw [h,← Draw.sub]
  refine Draw.cong _ fun x => ?_
  simp only [sum_mulVec,ip_sum_r,primary,Actor.mean_op,apart_pair,mean_pair,← Draw.sum]
  change N₂ v - (e.lines x).E (fun w => (e.lines x).E (fun t =>
    ∑ a, pair v (((scan e M).P x w).E a) (((scan e N).P x t).E a))) = _
  rw [← (e.lines x).const (N₂ v),← Draw.sub]
  refine Draw.cong _ fun w => ?_
  rw [← (e.lines x).const (N₂ v),← Draw.sub]
  exact Draw.cong _ fun t => mismatch v (M.line w) (N.line t) (e.scalar x) (e.scalar x)

#print axioms primary_score
end Channel
end MIPStar.GapFormal.ScalePrice
