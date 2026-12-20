import Connes.GapFormal.BlockMoment

/-! costramp.tex eq:rampdist. Sum the two bounds over all labels. -/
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

namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

open Bill
variable {Q : Grid}

variable {H : Op ι} (h : 0 ≤ H) (P R : Projectors F ι)

/-- Total projector change cost over all labels (eq:rampdist). -/
def full (H : Op ι) (P R : Projectors F ι) := ∑ i, delta H (P.E i) (R.E i)
/-- Total discarded cost over all labels (eq:rampdist). -/
def lost (H : Op ι) (P R : Projectors F ι) := ∑ i, ends H (P.E i) (R.E i)

/-- Summing the row contributions recovers the squared distance (eq:rampdist). -/
lemma sum_row (s : Xᴴ = X) (Y : Op ι) :
    (∑ i, row X Y (P.E i) (R.E i)) = sqF (X-Y) := by
  rw [diff,dot,s]
  simp only [row,sum_sub_distrib,sum_add_distrib,resolve_r,← Finset.mul_sum,
    ← tr_sum,← Matrix.sum_mul,P.sum,Matrix.mul_one]

include h in
/-- Total discarded cost is at most twice total change (eq:rampdist). -/
lemma lost_le : lost H P R ≤ 2*full H P R := by
  rw [lost,full,Finset.mul_sum]
  exact sum_le_sum fun i _ =>
    (le_add_of_nonneg_left (sqF_nn _)).trans (match_total h (orth P i) (orth R i))

/-- Integrated squared separation of two tests (eq:rampdist). -/
def sep (Q : Grid) := Q.normInt (fun u => sqF (test h P u-test h R u))

variable (k : Paired (pinch_pos P h) (pinch_pos R h) Q)
include k

/-- Bound integrated separation by the blended change cost (eq:rampdist). -/
theorem rampdist : sep h P R Q ≤ 2*blend*full H P R := by
  unfold sep test full
  simp_rw [← sum_row P R (cut_nn (pinch_pos P h) _).posSemidef.isHermitian.eq,
    Grid.norm_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (row_norm _ _ (orth P i) (orth R i) (pinch_left P H i) (pinch_right P H i)
    (pinch_left R H i) (pinch_right R H i) k).trans
    (match_charge _ _ h (orth P i) (orth R i) (pinch_left P H i) (pinch_right P H i)
      (pinch_left R H i) (pinch_right R H i) k)

/-- Bound integrated separation while retaining a deduction for discarded ends (eq:rampdist). -/
theorem rampends : sep h P R Q ≤ 2*full H P R - (1-1/t)*lost H P R := by
  unfold sep test full lost
  simp_rw [← sum_row P R (cut_nn (pinch_pos P h) _).posSemidef.isHermitian.eq,
    Grid.norm_sum,Finset.mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  exact (row_norm _ _ (orth P i) (orth R i) (pinch_left P H i) (pinch_right P H i)
    (pinch_left R H i) (pinch_right R H i) k).trans
    (match_lip _ _ h (orth P i) (orth R i) (pinch_right P H i) (pinch_left R H i) k)

#print axioms rampdist
#print axioms rampends
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
