import Connes.GapFormal.CompressedShift

/-! Dinur/paper/costgrove.tex, costrest.tex. Exact mean-square
cost of the second summand for the compressed action. -/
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

variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

open Real
local notation "RW" => (root n.W_pos)
local notation "YT" => ((rect v * RWᵀ)ᴴ)

/-- Compute a squared right action by pairing with its Gram operator (sec:grove). -/
lemma right_sq (Y : Op κ) :
    N₂ ((BR).op Y *ᵥ v) = pair v 1 (Bridge.gram Y) := by
  change N₂ (((1:Op ι) ⊗ₖ Y) *ᵥ v) = _
  rw [sq_factor,Bridge.gram,conjTranspose_one,Matrix.mul_one]

/-- The residual square root is contractive (sec:grove). -/
lemma root_drop : N₂ ((BR).op RW *ᵥ v) ≤ N₂ v := by
  rw [right_sq,Bridge.gram,root_star,root_sq]
  exact (pair_le_r v zero_le_one n.W_le).trans_eq (pair_one v)

/-- Compute the squared norm of the correction by a local sandwich (sec:grove). -/
lemma extra_sq {Y : Op κ} (h : Yᴴ = Y) :
    N₂ (extra v n Y) = pair v 1 (n.N*(Y*n.W*Y)*n.N) := by
  rw [extra,right_sq,Bridge.gram,conjTranspose_mul,conjTranspose_mul,
    n.N_pos.posSemidef.isHermitian.eq,h,root_star]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc RW RW,root_sq]

/-- Sum the corrections to obtain the compressed action cost (sec:grove). -/
theorem extra_cost :
    (Pts).E (fun z => ∑ a, N₂ (extra v n ((R.M z).E a))) =
      pair v 1 n.compressed := by
  simp only [extra_sq v n (mean_star R _ _),Player.compressed,L,← m_left,← m_right,
    Matrix.mul_sum,Matrix.sum_mul,pair_mix_r,pair_sum_r,Draw.E]

/-- The compressed action cost is nonnegative (sec:grove). -/
lemma compressed_nn : 0 ≤ pair v 1 n.compressed := by
  rw [← extra_cost]
  exact Draw.nn _ fun z => sum_nonneg fun a _ => sq_nonnegative _

#print axioms extra_cost
#print axioms root_drop
end Grove
end MIPStar.GapFormal.ScalePrice
