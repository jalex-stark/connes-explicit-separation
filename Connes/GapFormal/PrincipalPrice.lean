import Connes.GapFormal.WordConsumption

/-! Dinur/paper/costbatch.tex, summing the remaining terms.
This is the principal part with the negative q₁ vW term retained. -/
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

variable (j : ℕ)
local notation "Dⱼ" => (distance v (S₁) (S₂) j)
local notation "p₂" => (e.rawP M N v)

local notation "δ" => (slack v (e:=e) M N)
open Fee

/-- Apply the tail estimate after the first length (sec:ramp). -/
theorem after_one : futureCost v m n 2 ≤ Bill.bound p₂ (err₂ v m n) δ 2 := by
  have hp := ((vW_nn v M N m n).trans (vW_le v M N m n)).trans (variance_cap v e M N)
  exact Bill.tail _ hp (err_nn v M N m n) (slack_nn v M N) (future_limit v M N m n)
    (expand_future v M N m n) (consume v M N m n)
    (fun k hk => transfer_price v M N m n k (by omega))

/-- Price the principal contribution keeping the first residual variance deduction (sec:ramp). -/
theorem principal_price :
    Bill.a₁*futureC v m n 1 + Bill.b₁*futureC v m n 2 + Bill.G₀*futureS v m n 1 +
      Bill.q₁*vW v M N m n ≤ Bill.cost p₂ (vW v M N m n) (err₂ v m n) := by
  have a : δ 1 ≤ p₂-vW v M N m n := by
    rw [slack,loss_one,Nat.cast_one,one_mul]
    exact sub_le_sub_left (vW_le v M N m n) _
  have r := transfer_price v M N m n 1 (by norm_num)
  norm_num only [Nat.cast_one, mul_one,show (1:ℝ)+2 = 3 by norm_num] at r
  have b := Bill.head (slack_nn v M N 2) a (consume v M N m n 1) r (after_one v M N m n)
  rw [futureCost] at b
  unfold futureC futureS
  rw [future_step v m n 1 V₁ V₂,future_step v m n 1 m.good n.good,Bill.initial]
  exact b

#print axioms principal_price
end Grove
end MIPStar.GapFormal.ScalePrice
