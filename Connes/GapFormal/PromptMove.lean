import Connes.GapFormal.PromptFibre

/-! costenergy.tex eq:varD. Transfer the sharp centered incidence
bound to the point mean of the matrix-valued readings. -/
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
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

open Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

namespace Prompt
open Block
variable (T : Point F → Line F → Op ι)

variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Apply centered incidence to the smoothed point array (eq:varD). -/
lemma smooth_bound :
    varM (Pts) (smooth c T) ≤ W.s₀ * varM (Lns) (lineMean c T) := by
  simp only [var_flat,smooth,flat_mix,var_coords,(mean_coords ..).1,(mean_coords ..).2,
    Finset.mul_sum,mul_add]
  exact sum_le_sum fun i _ => add_le_add
    (line_bound c q (fun w => (HS.flat (lineMean c T w) i).re))
    (line_bound c q (fun w => (HS.flat (lineMean c T w) i).im))

/-- Bound the variation of point means by the two conditional variances and incidence (eq:varD). -/
lemma motion :
    √(change c T) ≤ √(lineLoss c T) + √(W.s₀ * (change c T + pointLoss c T)) := by
  have r := move_var (Pts) (fun x => HS.flat (pointMean c T x))
    (fun x => HS.flat (smooth c T x))
  have d (x : Point F) : N₂ (HS.flat (pointMean c T x)-HS.flat (smooth c T x)) =
      sqF (pointMean c T x-smooth c T x) := flat_sq (pointMean c T x-smooth c T x)
  simp_rw [d,← var_flat] at r
  refine r.trans (add_le_add (sqrt_le_sqrt (discrepancy c T)) (sqrt_le_sqrt ?_))
  rw [sums]
  exact (smooth_bound c T q).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (lines_nn c T)) (by norm_num [W.s₀]))

#print axioms motion
end Prompt
end Grove
end MIPStar.GapFormal.ScalePrice
