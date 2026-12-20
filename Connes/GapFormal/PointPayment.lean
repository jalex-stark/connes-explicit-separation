import Connes.GapFormal.PointFunding

/-! costflow.tex eq:rupper, using the sorted collision and whole-test
improvements and retaining the deficit at each pinching. -/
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

variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
local notation "P₁" => (Ramp.priceOp S (chargeOp m))


/-- Local point estimate from a sorted density score and a block price (eq:rupper). -/
theorem sufficient (s : Scored m) (w : BlockPrice S) : Sufficient S P₁ := by
  intro T B V a k g
  obtain ⟨u,v⟩ := k.tests g
  have f := mul_le_mul_of_nonneg_left v (by norm_num [mult] : 0 ≤ mult-1)
  have h := mul_le_mul_of_nonneg_left (point_score m s B k.pos (k.normalized g)) g.le
  have r := mul_le_mul_of_nonneg_left (loss_after S a B k.pos) mult_pos.le
  have b := incoming_price m w B k.pos V k.valid
  have c := k.price a g (charge_pos m)
  have e : payoff S T B V = tr ((1-T)*(B*B))-lam*effort S B V := by
    rw [payoff,k.star]
  have l := congrArg (fun t : ℝ => (mult-θ)*t) e
  unfold slack
  linarith only [u,f,h,r,b,c,l]

/-- Derive the decoder's static comparison from the collision and block estimates (eq:rupper). -/
theorem static_from_tests (s : Scored m) (w : BlockPrice S) : Ramp.Static S (chargeOp m) :=
  player_static m (sufficient m s w)

#print axioms sufficient
#print axioms static_from_tests
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
