import Connes.GapFormal.RampCharge

/-! costscaleprice.tex. Recover mass and the exact variance loss
from the two moments in the polynomial comparison. -/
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

namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}

variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
open Fee
variable {X : Op ι} (h : 0 ≤ X)

/-- Average square trace before averaging cutoffs (sec:scaleprice). -/
def pre (u : ℝ) := (Pts).E (fun x => (S.lines x).E
  (fun l => tr ((test h (S.P x l) u)^2)))

/-- Variance lost by squaring after averaging the cutoffs (sec:scaleprice). -/
def spread (u : ℝ) := pre S h u - tr ((total S h u)^2)

include h in
omit [Field F] in
/-- Compute the squared mass of a pinching by a single trace pairing (sec:scaleprice). -/
lemma mass_pinched (P : Projectors F ι) : tr ((pinch P X)^2) = tr (X*pinch P X) := by
  have l := diag_dot P X
  simp only [sqF,dot,pinch_star,h.posSemidef.isHermitian.eq] at l
  rw [pow_two,← l]

variable {Q : Grid} (b : Fits Q (spectra S h))
include b

/-- Recover the first moment of the full mean cutoff (sec:scaleprice). -/
lemma first_total :
    Q.avg (fun u => tr (total S h u)) = 37/32 * tr (X * D S X) := by
  simp only [total,atPoint,bary,mixed_trace,Grid.draw,D,← m_left,
    ← Draw.scale]
  exact Draw.cong _ fun x => Draw.cong _ fun l => by
    rw [test,trace_first _ (test_fits S h b x l),mass_pinched h]

/-- Recover the second moment before taking the mean cutoff (sec:scaleprice). -/
lemma second_pre : Q.avg (pre S h) = 74/69 * tr (X * D S X) := by
  unfold pre
  simp only [Grid.draw,D,← m_left,mixed_trace,← Draw.scale]
  exact Draw.cong _ fun x => Draw.cong _ fun l => by
    rw [test,trace_second _ (test_fits S h b x l),mass_pinched h]

/-- Express the integrated score by the pinched mass and the variance loss (sec:scaleprice). -/
lemma score_total :
    Q.avg (fun u => score (total S h u)) =
      gain*(tr (X^2)-energy S X) - cv*β^2*Q.avg (spread S h) := by
  unfold spread score
  rw [Grid.add,Grid.mul,Grid.mul,Grid.sub,first_total S h b,second_pre S h b,energy,
    pow_two X]
  unfold gain cv powerRatio t β
  ring

#print axioms score_total
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice
