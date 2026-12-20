import Connes.GapFormal.Spent

/-! Dinur/paper/costweighted.tex. The inequalities for N obtained by
opening just the first step, before the geometric and spectral estimates. -/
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
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] [Field F] (S : Scan F ι)
open Fee
local notation "Pts" => (Draw.uniform (Point F))

variable (R : View F ι) (v : Valid S R)
include v

/-- The surviving effect commutes with the remote variance (sec:weighted). -/
lemma keep_comm : Commute (1-spent S) (variance R) :=
  ((Commute.one_left _).sub_left (spent_local S _ v.var_remote))

/-- Bound the spent effect by opening the geometric recurrence once (sec:weighted). -/
lemma next_step :
    spent S ≤ (1-α) • lossOp S + α • (1 - (valueOp S R)^2) +
      α • (valueOp S R * spent S * valueOp S R) := by
  have he := insertion S R (1-spent S) v
    (fun Z hz => (Commute.one_left _).sub_left (spent_local S Z hz))
    (sub_nonneg.mpr (spent_le S))
  have k := add_le_add (le_refl ((1-α) • (1-lossOp S)))
    (smul_le_smul_of_nonneg_left he alpha_pos.le)
  rw [← unroll] at k
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,← pow_two] at k
  rw [le_sub_iff_add_le] at k
  rw [← sub_nonneg]
  convert sub_nonneg.mpr k using 1
  module

omit v in
/-- The line pinching channel preserves differences (sec:weighted). -/
lemma D_sub (X Y : Op ι) : D S (X-Y) = D S X-D S Y := by
  simp only [D,HS.pinch,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib,m_sub]

/-- Use the retained variance bound in the first pinching step (sec:weighted). -/
theorem open_first :
    D S (spent S) ≤ (2:ℝ) • (1-valueOp S R) +
    valueOp S R * spent S * valueOp S R - (1-valueOp S R) * spent S * (1-valueOp S R)
      - (1-spent S) * variance R := by
  have e := sub_nonneg.mpr (spent_le S)
  have g := (retained S R (1-spent S) v
    (fun Z hz => (Commute.one_left _).sub_left (spent_local S Z hz)) e).trans
      (compare_channels S _ e)
  rw [D_sub,D_one,le_sub_iff_add_le] at g
  rw [← sub_nonneg]
  convert sub_nonneg.mpr g using 1
  rw [two_smul]
  noncomm_ring

#print axioms next_step
#print axioms open_first
end Channel
end MIPStar.GapFormal.ScalePrice
