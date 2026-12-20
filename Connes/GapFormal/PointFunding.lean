import Connes.GapFormal.PointLoss

/-! costwhole.tex with costweighted.tex eq:deduct. Explicit total
allowance for the two tests, keeping the incoming directional drift. -/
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


/-- Target for the common-action block price. The whole test has weight U−1 (eq:deduct). -/
def BlockPrice (S : Scan F ι) : Prop :=
  ∀ (X : Op ι), 0 ≤ X →
    lam*(pieces S X + (mult-1)*whole S X) + mult*(1-keep)*energy S X ≤
    c₀*tr ((Channel.variance (primary S))*(X*X)) + lam/2*tr (leaked S*(X*X)) +
      (mult-θ)*lam/2*(energy S X+drift S X)

/-- costrest.tex, sorted version of costflow.tex eq:gupp. -/
def Scored : Prop :=
  ∀ (X : Op ι), 0 ≤ X → tr X = 1 →
    θ ≤ 1-collision S X + 433/100*tr (C₁*X) + θ*κ₀*tr (resol S m.good * X)

/-- Use the scored collision estimate to pay for the normalized point test (eq:deduct). -/
lemma point_score (s : Scored m) (X : Op ι) (h : 0 ≤ X) (q : tr X = 1) :
    θ ≤ 1-collision S X + tr (P₁*X) := by
  have e := bound_left (price_floor m) h
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,tr_add,tr_smul,tr_smul] at e
  have v : 433/100 ≤ c₀/f₀ := by norm_num [c₀,f₀,β,lam]
  have r := mul_le_mul_of_nonneg_right v (positive_pair (Player.primary_pos S) h)
  linarith only [s X h q,e,r]

/-- Use the block price and the incoming effort to pay for both tests (eq:deduct). -/
lemma incoming_price (w : BlockPrice S) (X : Op ι) (h : 0 ≤ X)
    (V : Action F ι) (v : Valid V) :
    lam*(pieces S X + (mult-1)*whole S X) + mult*(1-keep)*energy S X ≤
    tr (chargeOp m*(X*X)) + (mult-θ)*lam*effort S X V := by
  have f := mul_le_mul_of_nonneg_left (incoming S X V h v)
    (by norm_num [mult,θ,lam] : 0 ≤ (mult-θ)*lam)
  have g := mul_nonneg g_pos.le (positive_pair m.good_pos
    (square_pos h.posSemidef.isHermitian.eq))
  simp only [chargeOp,Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul]
  linarith only [w X h,f,g]

#print axioms point_score
#print axioms incoming_price
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
