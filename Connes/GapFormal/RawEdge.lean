import Connes.GapFormal.RawTravel

/-! costgrove.tex eq:largeractive. Active cutoff for degree 459. -/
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

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
open Real

/-- The raw collision rate is positive. -/
lemma err_pos : 0 < err := by norm_num [err]

/-! Keep the terminal ratio and widen the active component. -/

/-- Incidence correction at the raw collision rate. -/
def tipEdge := ratio*√err
/-- Active cutoff after completing the raw quadratic. -/
def tip := err + √(err^2 + 3/2*tipEdge^2)

/-- The incidence correction is nonnegative. -/
lemma tipEdge_nn : 0 ≤ tipEdge := mul_nonneg ratio_nn (sqrt_nonneg _)

/-- The resulting cutoff is nonnegative. -/
lemma tip_nn : 0 ≤ tip := add_nonneg err_pos.le (sqrt_nonneg _)

/-- The raw feedback slope covers the cutoff. -/
lemma tip_cap : tip ≤ slope := by
  rw [tip,← le_sub_iff_add_le',sqrt_le_iff,tipEdge,mul_pow,
    sq_sqrt err_pos.le,ratio,sq_sqrt (by norm_num [W.s₀])]
  norm_num [err,W.s₀,slope]

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
