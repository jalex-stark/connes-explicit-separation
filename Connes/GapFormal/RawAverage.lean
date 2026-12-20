import Connes.GapFormal.RawLedger

/-! costfirst.tex. Average the two square-root inputs and use the single test for P and J. -/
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


section
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
local notation "P₁" => (Ramp.priceOp S (chargeOp m))
local notation "K₁" => ((3/2 : ℝ) • chargeOp m)
local notation "P₂" => (Ramp.priceOp S K₁)

/-- The integrated bound, linear in the four traces. The argument X is the positive square root,
with no mass normalization required (sec:intermediate). -/
def Receipt : Prop :=
  ∀ X : Op ι, 0 ≤ X → Paid (tr (X*X)) (tr (C₁*(X*X))) (energy S X)
    (tr (chargeOp m*tau S (X*X)))

/-- Average the raw trace inequalities of both players (sec:intermediate). -/
lemma mean_charge {a b c d e f g h : ℝ} (p : Paid a b c d) (q : Paid e f g h) :
    Paid ((a+e)/2) ((b+f)/2) ((c+g)/2) ((d+h)/2) := by
  unfold Paid at *
  linarith only [p,q]

/-- Obtain the local trace comparison for a raw player (sec:intermediate). -/
theorem receipt (s : ScoreBound m) (w : Travel S) (j : Moves S) : Receipt m := by
  intro Y l
  simpa only [pow_two] using integrated S (charge_pos m)
    (Raw.static_from_tests m s (funded S w)) (Raw.from_motion S j) l

end

open Decoder Real Hash
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [Field F] [DecidableEq F] {e : Geometry F} {f : A → Point F → F}
  (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))

/-- Average the two comparisons at the residual square roots (sec:intermediate). -/
theorem receipts (p : Receipt m) (q : Receipt n) :
    Paid (res₂ v m n) (vW v M N m n) (energy₂ v M N m n) (charged v M N m n) := by
  have a := mean_charge (p _ (base_pos v n)) (q _ (base_pos (reverse v) m))
  rw [base_sq,base_sq,residual_average,input_average] at a
  exact a

/-- Charge both tests to the single point disagreement (sec:intermediate). -/
theorem charge_bound (bound : mBar v e M N + Fee.d*cBar v e M N + credit*vBar v e M N ≤
    qP*(2*e.rawP M N v) + (qJ/2)*(2*e.rawP M N v)) :
    charged v M N m n ≤
    Bill.total (e.rawP M N v) (e.rawP M N v) (vW v M N m n) (err₂ v m n) := by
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

/-- Bound mean physical failure in the first game by the squared factor 21 (sec:intermediate). -/
theorem failure (a : Receipt m) (b : Receipt n)
    (u : mBar v e M N + Fee.d*cBar v e M N + credit*vBar v e M N ≤
      qP*(2*e.rawP M N v) + (qJ/2)*(2*e.rawP M N v))
    (z : (1-slope)*√(err₂ v m n) ≤ √(2*e.rawP M N v) + slope*√(fail₂ v m n)) :
    fail₂ v m n ≤ 2*21^2*e.rawP M N v := by
  have hp := ((vW_nn v M N m n).trans (vW_le v M N m n)).trans (variance_cap v e M N)
  have hw := nonneg_work v M N m n
  have hl := err_nn v M N m n
  have hx : 0 ≤ fail₂ v m n :=
    div_nonneg (add_nonneg (pair_nn _ m.failure_pos zero_le_one)
      (pair_nn _ zero_le_one n.failure_pos)) (by norm_num)
  exact bound hp (vW_nn v M N m n) hl hx hw (receipts v M N m n a b)
    (failure_price v m n) (charge_bound v M N m n u) (energy_price v M N m n) z

#print axioms receipt
#print axioms failure
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
