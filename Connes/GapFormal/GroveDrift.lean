import Connes.GapFormal.StackDrop

/-! Dinur/paper/costgrove.tex eq:largeractive. The constant part
of the error is bounded by the discrepancy between the two mean readouts. -/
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

open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)


open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "U₀" => (fun a => weight v (m.U a))
local notation "E₁" => (fun a => weight v (m.E a))

/-- Weight the local prediction array by the square root of a label effect (eq:largeractive). -/
def localArray (a : A) (x : Point F) :=
  weight (Aat (κ:=κ) (S₁) x (f a x) *ᵥ v) (m.U a)

/-- Apply the remote point prediction to a weighted vector (eq:largeractive). -/
def remoteArray (e : Geometry F) (f : A → Point F → F) (X : Op ι) (a : A) (z : Point F) :=
  Bat (ι:=ι) (scan e N) z (f a z) *ᵥ weight v X

/-- The mean local array gives the success weight by slackness (eq:largeractive). -/
lemma local_mean (a : A) :
    (Pts).mean (localArray v M m a) = weight v (m.E a) := by
  unfold localArray weight Aat
  simp only [mulVec_mulVec,← map_mul,← apply_mix,Actor.mix_op,m_left]
  rw [← m.U_mean]
  rfl

include d in
omit [Fintype A] in
/-- The mean remote array equals the overall response of the parameter tests (eq:largeractive). -/
lemma remote_mean (X : Op ι) (a : A) :
    (Pts).mean (remoteArray v N e f X a) =
    (d.screen ι N a).overall (weight v X) := by
  rw [Design.response_mean]
  unfold remoteArray Bat
  simp only [← apply_mix,Actor.mix_op]
  rfl

/-- Sum the squared mean displacements over all labels (eq:largeractive). -/
def driftSum := ∑ a, (d.screen ι N a).drift (weight v (m.U a)) (weight v (m.E a))

/-- Bound the total displacement by the discrepancy of the two mean readouts (eq:largeractive). -/
lemma drift_bound : driftSum v d M N m ≤ gapCost v (S₁) (S₂) := by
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

#print axioms local_mean
#print axioms drift_bound
end Grove
end MIPStar.GapFormal.ScalePrice
