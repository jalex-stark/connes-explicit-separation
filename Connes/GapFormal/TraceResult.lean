import Connes.GapFormal.ChargeActive
import Connes.GapFormal.EnergyPrice
import Connes.GapFormal.GroveRecovery

/-! Dinur/paper/costscaleprice.tex. Combine the two active
alternatives with weights .883 and .117 before applying the feedback (sec:scaleprice). -/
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

section
open Fee Real

namespace Bill

section
variable {p v l x : ℝ}

/-- Rational upper bound from mixing the two active estimates. -/
def active (p v x : ℝ) :=
  (8853/10000)*(2*p-2*v)+(61/1000)*(2*p)+(92/10000000)*x

/-- Combine the active and cutoff estimates with weights 883 and 117 per thousand. -/
lemma active_price (hp : 0 ≤ p) (hv : 0 ≤ 2*p-2*v) (hl : 0 ≤ l) (hx : 0 ≤ x)
    (a : (1-cutoffB)*√l ≤ √(2*p-2*v)+cutoffB*√x)
    (b : (1-W.cutoff)*√l ≤ √2*W.lineCut*√p+W.cutoff*√x) :
    l ≤ active p v x := by
  have A := widen (sqrt_nonneg l) (loosen (sqrt_nonneg l) (sqrt_nonneg x) slope_B a)
  have e : √2*W.lineCut*√p ≤ limit*√(2*p) := by
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (√2),mul_assoc]
    exact mul_le_mul_of_nonneg_right line_bound (by positivity)
  have k : W.cutoff ≤ slope := by norm_num [W.cutoff,slope]
  have B := widen (sqrt_nonneg l) (loosen (sqrt_nonneg l) (sqrt_nonneg x) k
    (b.trans (add_le_add e le_rfl)))
  rw [sq_sqrt hl,sq_sqrt hv,sq_sqrt hx] at A
  rw [sq_sqrt hl,mul_pow,sq_sqrt (by positivity),sq_sqrt hx,limit] at B
  have g := add_le_add (mul_le_mul_of_nonneg_left A (by norm_num : (0:ℝ) ≤ 883/1000))
    (mul_le_mul_of_nonneg_left B (by norm_num : (0:ℝ) ≤ 117/1000))
  unfold active
  linarith only [g,hp,hv]

/-- Linear bound on failure before eliminating prediction error. -/
def upper (p j v l : ℝ) := (7424/100)*(2*p) + (6346/100)*(2*j) +
  (5182/100)*(2*v) + (847/100)*(2*p-2*v) + (4896/100)*l

/-- Eliminate prediction error to obtain the final point and batch prices. -/
theorem feedback {j : ℝ} (hp : 0 ≤ p) (hj : 0 ≤ j)
    (hw : 0 ≤ 2*p-2*v) (a : l ≤ active p v x) (b : x ≤ upper p j v l) :
    x ≤ W.wp*p + W.wj*j := by
  unfold active at a
  unfold upper at b
  norm_num [W.wp,W.wj,W.P₀,W.B₀]
  linarith only [a,b,hp,hj,hw]

end

/-! A single quadratic upper bound
for the exact survival, energy, and batch prices on unnormalized input. -/
open Hash

/-- Separate the squared sum of root costs using fixed rational weights (sec:scaleprice). -/
lemma two_roots {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (√u+√v)^2 ≤ (3456/1000)*u + (1+1000/2456)*v := by
  have a := sq_nonneg ((2456/1000)*√u-√v)
  rw [sub_sq,mul_pow,sq_sqrt hu,sq_sqrt hv] at a
  rw [add_sq,sq_sqrt hu,sq_sqrt hv]
  linarith only [a]

variable {p j v l x r e k : ℝ}

set_option maxHeartbeats 3000000 in
/-- Combine survival, energy and charge bounds into the linear failure bound (sec:scaleprice). -/
theorem upper_bound (hp : 0 ≤ p) (hj : 0 ≤ j) (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hw : 0 ≤ 2*p-2*v) (cost : Paid r v e k) (fail : x ≤ r+106/100*l)
    (h : k ≤ Bill.total p j v l)
    (g : e ≤ v+(√(2*p-2*v)+√(6*l))^2) : x ≤ upper p j v l := by
  have a := two_roots hw (show 0 ≤ 6*l by positivity)
  have b := two_roots (show 0 ≤ p-v by linarith) (show 0 ≤ 3*l by positivity)
  unfold Paid at cost
  norm_num [gain,coeff,β,t,θ,linearD,linearE] at cost
  norm_num [Bill.total,Bill.cost,a₁,b₁,q₁,c₀,G₀,w,α,ν,z₀,H₀,F₀,f₀,κ₀,θ,
    qP,qJ,credit,Fee.c,Fee.r,Fee.s,Fee.g,Fee.m,Fee.scale,Fee.d,β,lam,numerator,
    Scan.denominator,Prism.factor,chi] at h
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at b
  unfold upper
  linarith only [hp,hj,hv,hl,hw,cost,fail,h,g,a,b]

end Bill
end

/-! The remaining local trace
inequality for the letter measurements of one player (sec:scaleprice). -/
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

section
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
open Fee Bill

/-- The integrated bound, linear in the four traces. The argument X is the positive square root,
with no mass normalization required. -/
def TraceBound : Prop :=
  ∀ X : Op ι, 0 ≤ X → Bill.Paid (tr (X*X)) (tr (C₁*(X*X))) (energy S X)
    (tr (chargeOp m*tau S (X*X)))

/-- The linear trace estimate passes to the arithmetic mean. -/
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

/-- Apply the two local trace estimates to the averaged residual data. -/
theorem paid_average (p : TraceBound m) (q : TraceBound n) :
    Bill.Paid (res₂ v m n) (vW v M N m n) (energy₂ v M N m n) (charged v M N m n) := by
  have a := mean_paid (p _ (base_pos v n)) (q _ (base_pos (reverse v) m))
  rw [base_sq,base_sq,residual_average,input_average] at a
  exact a

omit [Field F] [DecidableEq F] in
/-- The actual batch disagreement is nonnegative. -/
lemma batch_nn : 0 ≤ e.rawJ M N v :=
  Draw.nn _ fun _ => Draw.nn _ fun _ =>
    div_nonneg (add_nonneg (event_nn ..) (event_nn ..)) (by norm_num)

end

/-! Failure cost from the single
local trace bound on each player's scan. -/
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

end Grove
end MIPStar.GapFormal.ScalePrice

/-! The exact terminal theorem from
one local trace statement and one independent cubic record game. -/
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F]
open Lists Signal Connes.Dinur.BridgeJoin

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]
open Grove Channel

variable [CharP F 2] (s : Fin 18 ↪ F)

/-- The single-player estimate before instantiating any batch (sec:scaleprice). -/
def LocalTrace : Prop :=
  ∀ (b : Bundle F) (ι : Type) [Fintype ι] [DecidableEq ι] (M : Instruments F ι)
    (m : Player (scan (b.geometry s) M) (report s)), TraceBound m

/-- Supply the decoder price from the local trace theorem and a compatible mask family
(sec:scaleprice). -/
theorem trace_price (q : Fintype.card F = 2^18) (h : LocalTrace s)
    (b : Bundle F) (k : Hash.Masks F) (hk : k.Fits b) : Priced s b := by
  intro ι κ _ _ _ _ M N m n v
  exact price v M N m n q (h _ ι M m) (h _ κ N n)
    (averaged_price v M N b s k hk) (design b s q)

variable [Nonempty X] (g : Source X Y I J F)
include g in
/-- sec:scaleprice. Select a batch with suitable masks and apply the local trace estimate. -/
theorem from_trace_trial (n : Sizes X Y F) (h : LocalTrace s) :
    HasTrial := by
  obtain ⟨b,k,hk⟩ := Hash.exists_bundle n.field
  exact from_source_trial g n s b (recovery s b n.field (trace_price s n.field h b k hk))

end MIPStar.GapFormal.ScalePrice.Codes
