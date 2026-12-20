import Connes.GapFormal.DecodeChoice

/-! costrank.tex, eq:direct and eq:signed with H=.656. -/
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


/-- The signed main term, with raw second moments of b and l in the last two slots (eq:direct). -/
def main (b l w r t : ℝ) := gamma*b*w - diff*r - (1+b)*l - diff*(t-l^2)

/-- The direct branch gives the required strict upper bound (eq:direct). -/
lemma direct (p : 914/1000 ≤ b) (m : l ≤ 1-b)
    (k : w ≤ limit+l) (i : b^2 ≤ r) (j : l^2 ≤ t) :
    main b l w r t < 9/1000 := by
  have bp : 0 ≤ gamma*b := by unfold gamma; linarith only [p]
  have u : 0 ≤ diff*b-1 := by unfold diff; linarith only [p]
  have x := mul_le_mul_of_nonneg_left k bp
  have y := mul_le_mul_of_nonneg_left m u
  unfold main gamma diff
  unfold gamma limit at x
  unfold diff at y
  linarith only [x,y,i,j,p,sq_nonneg (b-914/1000)]

/-- The signed supporting line gives the required strict upper bound (eq:direct). -/
lemma signed (m : l ≤ 1-b) (n : 0 ≤ l) (j : l^2 ≤ t)
    (k : gamma*b*w ≤ priceT b*limit + diff*(r-2*pivot b*b+(pivot b)^2) +
      priceC b*l + diff*t/4 + gamma*b*(103/10000)) :
    main b l w r t < 9/1000 := by
  simp only [main,priceC,priceT_eq,pivot,limit,gamma,diff] at k ⊢
  linarith only [k,mul_le_mul_of_nonneg_right m n,j,
    sq_nonneg (b-446/1300),sq_nonneg b]

#print axioms direct
#print axioms signed
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
