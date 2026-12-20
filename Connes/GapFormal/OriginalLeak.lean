import Connes.GapFormal.LeakEffect

/-! Dinur/paper/costbatch.tex eq:credit. Express the one-sided
operator M in terms of fine readouts before hashing. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 220000
set_option maxRecDepth 512

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] [Field F] (S : Scan F ι) (u : ι → ℂ)
  (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Original two-point leakage operator in eq:jointM. -/
def lossOp := mix (Pts).w fun x => mix (Pts).w fun y =>
  mix (S.lines x).w fun w => errorOp (S.P x w) (S.M y)

/-- The original leakage operator represents the averaged vector leakage (eq:credit). -/
lemma lossOp_form : ip u (lossOp S *ᵥ u) = S.amount u := by
  simp only [lossOp,m_ip,err_form,Scan.amount,Scan.original]

/-- Averaging preserves positivity of the original leakage (eq:credit). -/
theorem lossOp_pos : 0 ≤ lossOp S := by
  unfold lossOp
  refine mix_nn (Pts).pos _ fun x => mix_nn (Pts).pos _ fun y => ?_
  exact mix_nn (S.lines x).pos _ fun w => err_pos (S.P x w) (S.M y)

/-- The original leakage operator is at most the identity (eq:credit). -/
theorem lossOp_le : lossOp S ≤ 1 := by
  unfold lossOp
  refine mix_le (Pts).pos (Pts).total _ fun x =>
    mix_le (Pts).pos (Pts).total _ fun y => ?_
  exact mix_le (S.lines x).pos (S.lines x).total _ fun w => err_le (S.P x w) (S.M y)

#print axioms lossOp_form
#print axioms lossOp_pos
#print axioms lossOp_le
end Channel
end MIPStar.GapFormal.ScalePrice
