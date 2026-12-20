import Connes.GapFormal.ChargeEffect

/-! Dinur/paper/costscaleprice.tex, costbatch.tex. The two primary
deductions and the opposite-player credit for the current hashed batch. -/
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

open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)


open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))

open Fee Hash

/-- Combined scalar price after paying for leakage and subtracting the variance credit
(sec:scaleprice). -/
def Bill.total (p j v l : ℝ) :=
  Bill.cost p v l + (lam/2)*(qP*(2*p)+qJ*j-credit*v)

/-- Mean charge evaluated on the propagated residual inputs (sec:scaleprice). -/
def charged :=
  (post v M N n (chargeOp m)+post (reverse v) N M m (chargeOp n))/2

/-- Pay for the mean charge using the actual point and batch losses (sec:scaleprice). -/
theorem charge_price (bound : mBar v e M N + Fee.d*cBar v e M N + credit*vBar v e M N ≤
    qP*(2*e.rawP M N v) + (qJ/2)*(2*e.rawJ M N v)) :
    charged v M N m n ≤
    Bill.total (e.rawP M N v) (e.rawJ M N v) (vW v M N m n) (err₂ v m n) := by
  have a :
      post v M N n (chargeOp m) ≤ post v M N n (remainderOp m) +
        (lam/2)*(post v M N n (lossOp (S₁)) + Fee.d*post v M N n V₁) :=
    deduction_trace m (tau_pos _ (residual_pos v n))
  have b :
      post (reverse v) N M m (chargeOp n) ≤ post (reverse v) N M m (remainderOp n) +
        (lam/2)*(post (reverse v) N M m (lossOp (S₂)) + Fee.d*post (reverse v) N M m V₂) :=
    deduction_trace n (tau_pos _ (residual_pos _ m))
  have u := mul_le_mul_of_nonneg_left ((decrease v M N m n).trans bound) half_price
  unfold postM postC at u
  rw [charged,Bill.total]
  linarith only [a,b,u,remainder_price v M N m n]

#print axioms charge_price
end Grove
end MIPStar.GapFormal.ScalePrice
