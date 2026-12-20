import Connes.GapFormal.ReadingCloud
import Connes.GapFormal.ColumnNorm

/-! Dinur/paper/costdecode.tex and costgrove.tex. Transfer from
U to E for the entire alphabet before the orientation average. -/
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

/-- Apply a local label factor on the first tensor component (sec:label). -/
def weight (X : Op ι) := (AL).op X *ᵥ v

/-- Transfer the factor into the left side of a tensor pairing (sec:label). -/
lemma weighted_pair (X : Op ι) (Y : Op κ) : pair (weight v X) 1 Y = pair v (Bridge.gram X) Y := by
  change pair ((X ⊗ₖ (1:Op κ)) *ᵥ v) 1 Y = _
  rw [pair_factor,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one]; rfl

/-- Compute the squared weighted norm using the Gram operator (sec:label). -/
lemma weighted_sq (X : Op ι) : N₂ (weight v X) = pair v (Bridge.gram X) 1 := by
  rw [← pair_one,weighted_pair]

/-- A right operator passes through a left weight (sec:label). -/
lemma swap_weight (X : Op ι) (Y : Op κ) :
    (BR).op Y *ᵥ weight v X = weight ((BR).op Y *ᵥ v) X := by
  rw [weight,weight,mulVec_mulVec,mulVec_mulVec,(Actor.apart X Y).eq]

/-- Control total movement between the two label weights by failure (sec:label). -/
lemma total_move :
    ∑ a, N₂ (weight v (m.U a) - weight v (m.E a)) ≤ pair v m.failure 1 := by
  have p (X Y : Op ι) : weight v X - weight v Y = weight v (X-Y) := by
    rw [weight,weight,weight,map_sub,sub_mulVec]
  simp only [p,weighted_sq,← pair_sum_l]
  exact pair_le_l v m.gram_move zero_le_one

/-- Mismatch of the opposite readout after weighting by a label factor (sec:label). -/
def miss (T : A → Op ι) (a : A) :=
  (d.screen ι N a).cost (weight v (T a))

omit [Fintype A] in
/-- Each weighted mismatch is nonnegative (sec:label). -/
lemma miss_nn (T : A → Op ι) (a : A) :
    0 ≤ miss v d N T a := Cloud.nonneg _ _

/-- The successful weights recover the total prediction error (sec:label). -/
lemma actual_bad :
    ∑ a, miss v d N m.E a = badPred v m (scan e N) := by
  simp only [miss,Design.screen_cost,weighted_pair,Player.gram_E,badPred]

/-- Pass from successful to unweighted label factors at a cost of root failure (sec:label). -/
theorem transfer :
    √(∑ a, miss v d N m.U a) ≤ √(badPred v m (scan e N)) + √(pair v m.failure 1) := by
  rw [← actual_bad v d M N m]
  exact ((Costs.root (miss_nn v d N m.E)).plus (Costs.bound
    (fun a => sq_nonnegative _) (total_move v M m))).cover (miss_nn v d N m.U)
    (fun a => Cloud.triangle _ _ _)

#print axioms total_move
#print axioms actual_bad
#print axioms transfer
end Grove
end MIPStar.GapFormal.ScalePrice
