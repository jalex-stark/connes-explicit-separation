import Connes.GapFormal.RawReview

/-! costgrove.tex. Weighted active mass and its constant component. -/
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


open Real Decoder
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [DecidableEq F] {s : Slots e L T} {f : A → Point F → F}
  (M : Instruments F ι) (N : Instruments F κ)
  (d : Review s N f B) (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

/-- Raw mismatch against one weighted label (sec:grove). -/
def miss (T : A → Op ι) (a : A) :=
  (d.screen ι a).cost (weight v (T a))

omit [Fintype A] in
/-- Weighted mismatch is nonnegative (sec:grove). -/
lemma miss_nn (T : A → Op ι) (a : A) :
    0 ≤ miss v N d T a := Cloud.nonneg _ _

/-- Summing weighted mismatch for successful factors gives prediction error (sec:grove). -/
lemma actual_bad :
    ∑ a, miss v N d m.E a = badPred v m (scan e N) := by
  simp only [miss,Review.screen_cost,weighted_pair,Player.gram_E,badPred]

/-- Change from successful factors to label factors at the cost of root failure (sec:grove). -/
theorem active_transfer :
    √(∑ a, miss v N d m.U a) ≤ √(badPred v m (scan e N)) + √(pair v m.failure 1) := by
  rw [← actual_bad v M N d m]
  exact ((Costs.root (miss_nn v N d m.E)).plus (Costs.bound
    (fun a => sq_nonnegative _) (total_move v M m))).cover (miss_nn v N d m.U)
    (fun a => Cloud.triangle _ _ _)
include d in
omit [Fintype A] in
/-- Identify the remote mean array with the raw response mean (sec:grove). -/
lemma remote_mean (X : Op ι) (a : A) :
    (Pts).mean (remoteArray v N e f X a) =
    (d.screen ι a).overall (weight v X) := by
  rw [Review.response_mean]
  unfold remoteArray Bat
  simp only [← apply_mix,Actor.mix_op]
  rfl

/-- Sum the mean displacements over the label alphabet (sec:grove). -/
def driftSum := ∑ a, (d.screen ι a).drift (weight v (m.U a)) (weight v (m.E a))

/-- Charge all mean displacements to the ordinary discrepancy (sec:grove). -/
lemma drift_bound : driftSum v M N d m ≤ gapCost v (S₁) (S₂) := by
  rw [← mean_gap]
  refine le_trans (b:=∑ a, (Pts).E fun x =>
    N₂ (weight (offset v (S₁) (S₂) x (f a x)) (m.U a))) ?_ ?_
  · refine sum_le_sum fun a _ => ?_
    rw [Cloud.drift,← local_mean,← remote_mean,← mean_diff]
    refine ((Pts).jensen _).trans_eq (Draw.cong _ fun x => ?_)
    rw [localArray,remoteArray,Bat,swap_weight,offset,sub_mulVec]
    simp only [weight,Matrix.mulVec_sub,Bat]
  · rw [← Draw.sum]
    exact Draw.mono _ fun x => drop m (offset v (S₁) (S₂) x) (fun a => f a x)

#print axioms actual_bad
#print axioms active_transfer
#print axioms drift_bound
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
