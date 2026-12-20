import Connes.GapFormal.PaidDensity

/-! Dinur/paper/costscaleprice.tex. Failure cost from the single
local trace bound on each player's scan. -/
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

open Fee

/-- Derive the two final prices for physical failure from the local trace bounds
(sec:scaleprice). -/
theorem price [CharP F 2] (q : Fintype.card F = 2^18)
    (a : TraceBound m) (b : TraceBound n)
    (u : mBar v e M N + Fee.d*cBar v e M N + credit*vBar v e M N ≤
      qP*(2*e.rawP M N v) + (qJ/2)*(2*e.rawJ M N v)) (g : Design c e f) :
    fail₂ v m n ≤ W.wp*e.rawP M N v + W.wj*e.rawJ M N v := by
  have hp := ((vW_nn v M N m n).trans (vW_le v M N m n)).trans (variance_cap v e M N)
  have hj := batch_nn v (e:=e) M N
  have hw := nonneg_work v M N m n
  have hl := err_nn v M N m n
  have hx : 0 ≤ fail₂ v m n :=
    div_nonneg (add_nonneg (pair_nn _ m.failure_pos zero_le_one)
      (pair_nn _ zero_le_one n.failure_pos)) (by norm_num)
  have t := Bill.active_price hp hw hl hx (larger_active v g M N m n q)
    (cutoff v g M N m n q)
  exact Bill.feedback hp hj hw t (Bill.upper_bound hp hj (vW_nn v M N m n) hl hw
    (paid_average v M N m n a b) (failure_price v m n) (charge_price v M N m n u)
    (energy_price v M N m n))

#print axioms price
end Grove
end MIPStar.GapFormal.ScalePrice
