import Connes.GapFormal.HarmonicOff

/-! costblock.tex eq:blockloss with the mean POVM in costmean.tex.
The loss is bounded by the defect of the mean effect itself. -/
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

variable (P R : Projectors F ι)


include h in
/-- Pay for an off-diagonal product using the pinching defect (eq:blockloss). -/
lemma off_pay {M : Op ι} (g : Mᴴ = M) :
    sqF (pinch P H * off P M) ≤ tr (defectOp P M * H^2) := by
  have e := defect_pos P H h.posSemidef.isHermitian.eq
  rw [defectOp,sub_nonneg] at e
  rw [hs_right _ (pinch_pos P h).posSemidef.isHermitian.eq,off_star P g,← pow_two]
  have w : pinch P ((pinch P H)^2) = (pinch P H)^2 := by
    rw [pow_two,pull_first P (plain_comm P H),diag_id]
  have k := pinch_pair P ((off P M)^2) ((pinch P H)^2)
  rw [off_square,w] at k
  rw [← k]
  refine (bound_right e (defect_pos P M g)).trans_eq ?_
  rw [← pinch_pair,defect_pinched]

/-- Control the averaged loss of embedded correlation by the original defect (eq:blockloss). -/
lemma leak_mean (k : Rule Q h P) {M : Op ι} (g : Mᴴ = M) :
    Q.avg (fun u => tr (sample Q h P u*M*sample Q h P u*M)) -
      (∑ i, Q.avg fun u => tr (slice Q h P i u*M*slice Q h P i u*M)) ≤
    tr (defectOp P M * H^2) := by
  have e := Grid.mono Q.toGrid (off_leak Q h P M)
  rw [Grid.sub,Grid.sum] at e
  exact e.trans ((norm_moment _ Q k.total _).le.trans (off_pay h P g))

#print axioms leak_mean
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
