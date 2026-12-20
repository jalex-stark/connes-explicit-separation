import Connes.GapFormal.FlowTaylor

/-! costrest.tex. Pinching reduces the squared shortfall. A pointwise
version of completing the square pays the retained penalty. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

open BridgeLift Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

variable (P : Projectors A ι)

/-- Move pinching across a trace pairing (sec:inspect). -/
lemma pinch_pair (X Y : Op ι) : tr (pinch P X * Y) = tr (X * pinch P Y) := by
  simp only [pinch,Matrix.mul_sum,Matrix.sum_mul,tr_sum,Channel.turn]

/-- Pinching preserves the real trace (sec:inspect). -/
lemma pinch_total (X : Op ι) : tr (pinch P X) = tr X := by
  simpa only [pinch_one,Matrix.mul_one] using pinch_pair P X 1

/-- A function of the pinched matrix is fixed by pinching (sec:inspect). -/
lemma pinch_fc (f : ℝ → ℝ) :
    pinch P (fc (pinch_pos P a) f) = fc (pinch_pos P a) f := by
  apply BridgeWalsh.proj_ext P
  intro i
  have e := fc_reduce (pinch_pos P a)
    ((pinch_left P X i).trans (pinch_right P X i).symm) f
  rw [pinch_right,e,Matrix.mul_assoc,(orth P i).sq]

include a in
/-- Pinching decreases the spectral deficit (sec:inspect). -/
theorem deficit_pinch : spectral deficit (pinch P X) ≤ spectral deficit X := by
  have e := deficit_tangent (pinch_pos P a) a
  rwa [Matrix.mul_sub,tr_sub,← pinch_pair,pinch_fc a P shortfall,sub_self,mul_zero,sub_zero] at e

/-- The spectral shortfall is positive (sec:inspect). -/
lemma shortfall_pos : 0 ≤ fc a shortfall := by
  rw [← map_zero (fc a)]
  exact fc_le a fun _ => shortfall_nn _

/-- The spectral shortfall dominates the untruncated difference (sec:inspect). -/
lemma shortfall_le : keep • (1:Op ι)-X ≤ fc a shortfall := by
  have g : fc a (keep • (1:ℝ → ℝ)-id) ≤ fc a shortfall := by
    apply fc_le
    intro i
    rw [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact le_max_left _ _
  rwa [map_sub,map_smul,map_one,fc_id] at g

/-- Use the pinched shortfall to cover the weighted pinching defect (sec:inspect). -/
theorem defect_pay (h : Yᴴ = Y) :
    keep*tr (defectOp P Y) - tr (X*defectOp P Y) ≤
      tr (fc (pinch_pos P a) shortfall * pinch P (Y*Y)) := by
  have r := bound_left (shortfall_le (pinch_pos P a)) (defect_pos P Y h)
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,tr_sub,tr_smul,pinch_pair,defect_pinched] at r
  exact r.trans (bound_right (by rw [← pow_two]; exact defect_le P Y h)
    (shortfall_pos _))

#print axioms deficit_pinch
#print axioms defect_pay
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
