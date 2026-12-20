import Connes.GapFormal.FailureLedger

/-! Dinur/paper/costscaleprice.tex. The remaining local trace
inequality for the letter measurements of one player. -/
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

variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

open Fee Bill

/-- The integrated bound, linear in the four traces. The argument X is the positive square root,
with no mass normalization required (sec:scaleprice). -/
def TraceBound : Prop :=
  ∀ X : Op ι, 0 ≤ X → Bill.Paid (tr (X*X)) (tr (C₁*(X*X))) (energy S X)
    (tr (chargeOp m*tau S (X*X)))

/-- The linear trace estimate passes to the arithmetic mean (sec:scaleprice). -/
lemma mean_paid {a b c d e f g h : ℝ} (p : Paid a b c d) (q : Paid e f g h) :
    Paid ((a+e)/2) ((b+f)/2) ((c+g)/2) ((d+h)/2) := by
  unfold Paid at *
  linarith only [p,q]

end Grove
namespace Grove
open HS Channel Wire Leakage Decoder
variable {A F ι κ : Type} [Fintype A] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable (v : ι × κ → ℂ)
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

/-- Apply the two local trace estimates to the averaged residual data (sec:scaleprice). -/
theorem paid_average (p : TraceBound m) (q : TraceBound n) :
    Bill.Paid (res₂ v m n) (vW v M N m n) (energy₂ v M N m n) (charged v M N m n) := by
  have a := mean_paid (p _ (base_pos v n)) (q _ (base_pos (reverse v) m))
  rw [base_sq,base_sq,residual_average,input_average] at a
  exact a

omit [Field F] [DecidableEq F] in
/-- The actual batch disagreement is nonnegative (sec:scaleprice). -/
lemma batch_nn : 0 ≤ e.rawJ M N v :=
  Draw.nn _ fun _ => Draw.nn _ fun _ =>
    div_nonneg (add_nonneg (event_nn ..) (event_nn ..)) (by norm_num)

#print axioms paid_average
#print axioms batch_nn
end Grove
end MIPStar.GapFormal.ScalePrice
