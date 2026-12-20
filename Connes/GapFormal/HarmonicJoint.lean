import Connes.GapFormal.HarmonicDeduct

/-! costweighted.tex eq:deduct. Condition on x and price both spreads together. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

open Real
variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)


/-- Mean trace offset over independent directions and all letters (eq:deduct). -/
def relief (H : Op ι) := p.E fun j => p.E fun l =>
  ∑ i, offset H ((T j).E i) ((T l).E i)

variable (k : ∀ j, Rule Q h (T j))
  (r : ∀ j l, Link (pinch_pos (T j) h) (pinch_pos (T l) h) Q)
include k r

/-- Sum the matched label deductions and take the conditional expectation (eq:deduct). -/
lemma local_deduction :
    827/1000*(2*Q.avg (stackVar Q h p T)) + 346/1000*avglost p T H +
      654/1000*reserve p T H ≤ 2417/1000*avgfull p T H + (1/3)*relief p T H := by
  rw [pair_stack]
  simp only [avglost,reserve,avgfull,relief,← Draw.scale,← Draw.add]
  refine p.mono fun j => p.mono fun l => ?_
  simp only [Block.lost,Block.full,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [pair_eq Q h _ _ (k j) (k l)]
  exact deducted _ _ Q h (orth (T j) i) (orth (T l) i)
    (pinch_left _ _ _) (pinch_right _ _ _) (pinch_left _ _ _) (pinch_right _ _ _) (r j l)

/-- Pay for conditional variance and local mismatch jointly with the trace offset (eq:deduct). -/
theorem local_joint :
    Q.avg (scatter Q h p T) + Q.avg (gapCost Q h p T) ≤
      2417/1000*avgfull p T H + (1/3)*relief p T H := by
  have c := Grid.mono Q.toGrid (combined_cap Q h p T)
  rw [Grid.add,Grid.add,Grid.mul] at c
  linarith only [c,local_deduction Q h p T k r,side_cap Q h p T k,side_second Q h p T k]

#print axioms local_joint
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
