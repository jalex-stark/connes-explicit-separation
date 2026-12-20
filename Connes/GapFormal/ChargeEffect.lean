import Connes.GapFormal.MeanLeakage
import Connes.GapFormal.RemainderPrice

/-! Dinur/paper/costreuse.tex eq:returnflow and costbatch.tex
eq:mr. Use the full charge only after taking the positive inverse. -/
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

variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

open Fee Bill

/-- The positive operator K of the two-penalty argument (eq:returnflow). -/
def chargeOp := c₀ • C₁ + (lam/2) • leaked S + G₀ • m.good

/-- Half the penalty weight is nonnegative (eq:returnflow). -/
lemma half_price : 0 ≤ lam/2 := by norm_num [lam]

/-- The charge operator is positive (eq:returnflow). -/
lemma charge_pos : 0 ≤ chargeOp m :=
  add_nonneg (add_nonneg (smul_nonneg (by norm_num [c₀]) (Player.primary_pos _))
    (smul_nonneg half_price (leaked_pos _))) (smul_nonneg g_pos.le m.good_pos)

/-- Bound the full charge by the remainder plus leakage and variance (eq:returnflow). -/
theorem deduction : chargeOp m ≤
    remainderOp m + (lam/2) • (lossOp S + Fee.d • C₁) := by
  refine le_trans ?_ (add_le_add le_rfl (smul_le_smul_of_nonneg_left
    (add_le_add (loss_lower S) le_rfl) half_price))
  apply le_of_eq
  unfold chargeOp remainderOp a₁ b₁
  module

/-- Apply the operator deduction under the trace against a positive input (eq:returnflow). -/
theorem deduction_trace {X : Op ι} (h : 0 ≤ X) :
    tr (chargeOp m*X) ≤ tr (remainderOp m*X) +
      (lam/2)*(tr (lossOp S*X) + Fee.d*tr (C₁*X)) := by
  refine (bound_left (deduction m) h).trans_eq ?_
  simp only [Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul]

#print axioms charge_pos
#print axioms deduction_trace
end Grove
end MIPStar.GapFormal.ScalePrice
