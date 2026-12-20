import Connes.GapFormal.StackBranches

/-! Dinur/paper/costdecode.tex eq:cutoff. Sum over all successful
labels with the correct multiplicity for each of the three terms. -/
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

local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

/-- Squared distance from the local prediction to the remote sampled response (eq:cutoff). -/
def apartCost (a : A) :=
  dist c (localArray v M m a) ((d.screen ι N a).response (weight v (m.U a)))

/-- Sum the distances at cost twice the ordinary disagreement (eq:cutoff). -/
lemma apart_sum :
    ∑ a, apartCost v d M N m a ≤ 2 * e.rawP M N v := by
  refine le_trans (le_of_eq ?_) (budget_branch v d M N m (difference v) 2 (joint v))
  simp only [apartCost,dist,Cloud.size₂,Cloud.response,Gate.sampled,
    Design.single,swap_weight]
  simp only [localArray,branch,difference,Aat,weight,Matrix.mulVec_sub]

variable [CharP F 2] (q : Fintype.card F = 2^18)
include d q

/-- Apply the line cutoff to the two exclusive stacks (eq:cutoff). -/
lemma stack_cutoff :
    √loss ≤ √(e.rawP M N v)+√h*√(e.rawP M N v)+ratio*√(2*e.rawP M N v) +
      cutoffA*fullD := by
  have p := Costs.bound (fun a => Cloud.size_nn _) (branch_L v d M N m)
  have r := Costs.bound (fun a => Cloud.size_nn _) (branch_R v d M N m)
  have g := Costs.bound (fun a => dist_nn _ _ _) (apart_sum v d M N m)
  have s : Costs (fun a => √(miss v d N m.U a)) fullD :=
    (Costs.root (miss_nn v d N m.U)).trans (transfer v d M N m)
  have k : 0 ≤ cutoffA := add_nonneg h_pos.le edge_nn
  conv_lhs => rw [← actual_bad v d M N m]
  refine (((p.plus (r.scale (sqrt_nonneg _))).plus
    (g.scale ratio_nn)).plus (s.scale k)).cover (miss_nn v d N m.E) fun a => ?_
  have b := (d.screen ι N a).cutoff c (weight v (m.U a)) (localArray v M m a)
    (branch M N m (onlyL v) c a) (branch M N m (onlyR v) c a)
    (branch_sum v d M N m a) (branch_fixed v d M N m a) q
  rw [local_mean] at b
  exact b

/-- Obtain the one-sided estimate with the chosen line constants (eq:cutoff). -/
theorem one_cutoff :
    √loss ≤ √2*W.lineCut*√(e.rawP M N v) + W.cutoff*fullD := by
  refine (stack_cutoff v d M N m q).trans (add_le_add (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right cutoff_cap (by positivity)))
  change _ = √2*((1+√h)/√2 + ratio)*√(e.rawP M N v)
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),mul_add,mul_div_cancel₀ _ (by positivity)]
  ring

#print axioms apart_sum
#print axioms one_cutoff
end Grove
end MIPStar.GapFormal.ScalePrice
