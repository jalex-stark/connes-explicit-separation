import Connes.GapFormal.StackFactors

/-! Dinur/paper/costdecode.tex. Drop the prediction factors
after grouping by the scalar. The same lemma works on residual vectors. -/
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

/-- Collect squared weighted norms into a sum of Gram operators (sec:label). -/
lemma sum_weight (X : A → Op ι) :
    ∑ a, N₂ (weight v (X a)) = pair v (∑ a, Bridge.gram (X a)) 1 := by
  simp only [weighted_sq,pair_sum_l]

/-- The unweighted label factors do not increase total energy (sec:label). -/
lemma sum_U : ∑ a, N₂ (weight v (m.U a)) ≤ N₂ v := by
  rw [sum_weight]
  simp only [Player.gram_U,m.sumT]
  exact (pair_le_l v m.P_le zero_le_one).trans_eq (pair_one v)

/-- Group labels by their scalar prediction before dropping the factors (sec:label). -/
lemma drop (x : B → ι × κ → ℂ) (g : A → B) :
    ∑ a, N₂ (weight (x (g a)) (m.U a)) ≤ ∑ b, N₂ (x b) := by
  refine le_trans (b:=∑ a, ∑ b, N₂ (weight (x b) (m.U a))) ?_ ?_
  · refine sum_le_sum fun a _ => single_le_sum (f:=fun b => N₂ (weight (x b) (m.U a)))
      (fun _ _ => sq_nonnegative _) (mem_univ _)
  rw [sum_comm]
  exact sum_le_sum fun b _ => sum_U _ m

variable (S R)

/-- First player's mean point effect lifted to the joint space (sec:label). -/
def Aat (x : Point F) (i : F) := (AL).op ((S.M x).E i)
/-- Second player's mean point effect lifted to the joint space (sec:label). -/
def Bat (x : Point F) (i : F) := (BR).op ((R.M x).E i)
/-- Difference of the two point effects applied to the vector (sec:label). -/
def offset (x : Point F) (i : F) := (Aat (κ:=κ) S x i - Bat (ι:=ι) R x i) *ᵥ v

/-- The mean sum of squared offsets is the point discrepancy (sec:label). -/
lemma mean_gap [Field F] :
    (Pts).E (fun x => ∑ i, N₂ (offset v S R x i)) = gapCost v S R := by
  rw [gapCost,meanGap,m_ip]
  refine Draw.cong _ fun x => ?_
  rw [sum_mulVec,ip_sum_r]
  refine sum_congr rfl fun i _ => (form_sq ?_ _).symm
  rw [Aat,Bat,conjTranspose_sub,((AL).positive (mean_pos S x i)).posSemidef.isHermitian.eq,
    ((BR).positive (mean_pos R x i)).posSemidef.isHermitian.eq]

#print axioms drop
#print axioms mean_gap
end Grove
end MIPStar.GapFormal.ScalePrice
