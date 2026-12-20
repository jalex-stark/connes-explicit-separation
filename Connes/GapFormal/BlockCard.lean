import Connes.GapFormal.BlockConditional

/-! costscaleprice.tex. Aggregate simultaneous bounds over points. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 230000
set_option maxRecDepth 512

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

variable [Field F] (S : Scan F ι) {H : Op ι} (h : 0 ≤ H)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

/-- Twice the directional variance trace (sec:scaleprice). -/
def D₀ (H : Op ι) := 2*tr (C₁*H^2)
/-- Average discarded cost over all points (sec:scaleprice). -/
def A₀ (H : Op ι) := (Pts).E fun x => avglost (S.lines x) (S.P x) H

/-- Mean conditional variance of the cutoffs (sec:scaleprice). -/
def withinPt (u : ℝ) := (Pts).E fun x => cond h (S.lines x) (S.P x) u
/-- Variance of cutoff means between points (sec:scaleprice). -/
def betweenPt (u : ℝ) := varM (Pts) fun x => atPoint S h x u
/-- Mean pinching energy evaluated at the separate point means (sec:scaleprice). -/
def atEnergy (u : ℝ) := (Pts).E fun x => (S.lines x).E fun l =>
  sqF (off (S.P x l) (atPoint S h x u))

/-- The average discarded cost is nonnegative (sec:scaleprice). -/
lemma A_pos (H : Op ι) : 0 ≤ A₀ S H := by
  unfold A₀ avglost lost ends
  exact (Pts).nn fun x => (S.lines x).nn fun _ => (S.lines x).nn fun _ =>
    sum_nonneg fun _ _ => add_nonneg (sqF_nn _) (sqF_nn _)

include h in
/-- The directional variance trace is nonnegative (sec:scaleprice). -/
lemma D_pos : 0 ≤ D₀ S H := mul_nonneg (by norm_num) (var_pos S h)

include h in
/-- Bound the discarded cost by twice the directional budget (sec:scaleprice). -/
lemma A_cap : A₀ S H ≤ 2*D₀ S H := by
  have e := (Pts).mono fun x => lost_cap h (S.lines x) (S.P x)
  rw [Draw.scale,delta_average h S] at e
  exact e

#print axioms A_cap
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
