import Connes.GapFormal.DecodeSigned

/-! costrank.tex, eq:signed. One linear choice over the lower interval. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable {b a c G d t w s l x y z e r u v : ℝ}


/-- The linear error price is nonnegative on the lower interval (eq:signed). -/
lemma cost_pos (p : 0 ≤ x) : 0 ≤ priceC x := by
  unfold priceC diff
  linarith only [p]

/-- Compute the modal price with the actual quadratic coefficient (eq:signed). -/
lemma priceT_eq (x : ℝ) : priceT x = gamma*x*pivot x + (gamma*x)^2*25/333 := by
  unfold priceT diff
  ring

/-- Verify the support conditions throughout the lower interval (eq:signed). -/
lemma supported (p : 0 ≤ x) (q : x ≤ 914/1000) :
    Support (gamma*x) diff (pivot x) (priceC x) (priceT x) := by
  have u := mul_nonneg p (sub_nonneg.mpr q)
  constructor <;> simp only [priceC,priceT_eq,pivot,gamma,diff]
  · linarith only [p]
  · norm_num
  · linarith only [q]
  · linarith only [sq_nonneg x]
  · linarith only [p,u]
  · linarith only [q,u]
  · linarith only [sq_nonneg (1-395/1000*x-433*x/666)]
  · intro y
    linarith only [sq_nonneg (y-395/1000*x-433*x/666)]

#print axioms supported
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
