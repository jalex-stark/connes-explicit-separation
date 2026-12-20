import Connes.GapFormal.RawStatic
import Connes.GapFormal.PointPayment

/-! costweighted.tex eq:deduct and costwhole.tex at weights 1.5 and .15. -/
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


variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
local notation "P₁" => (Ramp.priceOp S (chargeOp m))
local notation "K₁" => ((3/2 : ℝ) • chargeOp m)
local notation "P₂" => (Ramp.priceOp S K₁)

/-- One block price covering both tests for the long reports (eq:deduct). -/
def Funded (S : Scan F ι) : Prop :=
  ∀ (X : Op ι), 0 ≤ X →
    lam*(3/2*pieces S X + (big-3/2)*whole S X) + big*(1-keep)*energy S X ≤
    3/2*(c₀*tr ((Channel.variance (primary S))*(X*X)) + lam/2*tr (leaked S*(X*X))) +
      (big-θ)*lam/2*(energy S X+drift S X)

/-- costrest.tex. The first-game score needs the smaller threshold 2θ/3 (eq:deduct). -/
def ScoreBound : Prop :=
  ∀ (X : Op ι), 0 ≤ X → tr X = 1 →
    2*θ/3 ≤ 1-collision S X + 433/100*tr (C₁*X) + θ*κ₀*tr (resol S m.good * X)

/-- The price from the scaled charge is three halves of the original price (eq:deduct). -/
lemma scale_price : P₂ = (3/2:ℝ) • P₁ := by
  rw [Ramp.price_eq,Ramp.price_eq,map_smul,smul_comm]

/-- Scale the collision comparison to the raw test weights (eq:deduct). -/
lemma score_price (s : ScoreBound m) (X : Op ι) (h : 0 ≤ X) (q : tr X = 1) :
    θ ≤ 3/2*(1-collision S X) + tr (P₂*X) := by
  have e := bound_left (price_floor m) h
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,tr_add,tr_smul,tr_smul] at e
  have v : 433/100 ≤ c₀/f₀ := by norm_num [c₀,f₀,β,lam]
  have r := mul_le_mul_of_nonneg_right v (positive_pair (Player.primary_pos S) h)
  rw [scale_price m,Matrix.smul_mul,tr_smul]
  linarith only [s X h q,e,r]

/-- Pay for the separate and whole tests at the raw weights (eq:deduct). -/
lemma block_price (w : Funded S) (X : Op ι) (h : 0 ≤ X)
    (V : Action F ι) (v : Valid V) :
    lam*(3/2*pieces S X + (big-3/2)*whole S X) + big*(1-keep)*energy S X ≤
    tr (K₁*(X*X)) + (big-θ)*lam*effort S X V := by
  have f := mul_le_mul_of_nonneg_left (incoming S X V h v)
    (by norm_num [big,θ,lam] : 0 ≤ (big-θ)*lam)
  have g := mul_nonneg g_pos.le (positive_pair m.good_pos
    (square_pos h.posSemidef.isHermitian.eq))
  simp only [chargeOp,Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul]
  linarith only [w X h,f,g]

#print axioms score_price
#print axioms block_price
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
