import Connes.GapFormal.FlowPair

/-! costreuse.tex, the retained second square in eq:returnflow. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "G₁" => (gradient S T B V)

open Ramp
variable {K : Op ι}
local notation "P₁" => (priceOp S K)

/-- Move the price identity into a trace pairing (eq:returnflow). -/
lemma price_pair (S : Scan F ι) (K Y : Op ι) :
    tr (K*Y) = f₀*tr (priceOp S K*Y) - lam/2*tr (priceOp S K*L S Y) := by
  conv_lhs => rw [← price_identity S K]
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,tr_sub,tr_smul,tr_smul,L_trace]

include k in
/-- Use the optimizer equation to retain the second price term (eq:returnflow). -/
theorem Choice.price (a : 0 ≤ T) (g : 0 < u₀) (h : 0 ≤ K) :
    tr (K*(B*B)) + u₀*tr (P₁*B) ≤ tr (P₁*((β • (1:Op ι)-T)*(B*B))) := by
  have p := price_pos S h
  have l := bound_right (gamma_lower S B V) p
  rw [k.star,Matrix.mul_sub,tr_sub] at l
  have e := k.pair a g p
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_sub,tr_sub,tr_sub] at e
  rw [price_pair S K,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_smul,tr_sub,tr_smul,f₀]
  linarith only [e,mul_le_mul_of_nonneg_left l lam_pos.le]

#print axioms Choice.price
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
