import Connes.GapFormal.RemainderPrice

/-! Dinur/paper/costreuse.tex eq:returnflow and costbatch.tex
eq:mr. Use the full charge only after taking the positive inverse. -/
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
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

section
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
open Fee Bill

/-- The positive operator K of the two-penalty argument. -/
def chargeOp := c₀ • C₁ + (lam/2) • leaked S + G₀ • m.good

/-- Half the penalty weight is nonnegative. -/
lemma half_price : 0 ≤ lam/2 := by norm_num [lam]

/-- The charge operator is positive. -/
lemma charge_pos : 0 ≤ chargeOp m :=
  add_nonneg (add_nonneg (smul_nonneg (by norm_num [c₀]) (Player.primary_pos _))
    (smul_nonneg half_price (leaked_pos _))) (smul_nonneg g_pos.le m.good_pos)

/-- Bound the full charge by the remainder plus leakage and variance. -/
theorem deduction : chargeOp m ≤
    remainderOp m + (lam/2) • (lossOp S + Fee.d • C₁) := by
  refine le_trans ?_ (add_le_add le_rfl (smul_le_smul_of_nonneg_left
    (add_le_add (loss_lower S) le_rfl) half_price))
  apply le_of_eq
  unfold chargeOp remainderOp a₁ b₁
  module

/-- Apply the operator deduction under the trace against a positive input. -/
theorem deduction_trace {X : Op ι} (h : 0 ≤ X) :
    tr (chargeOp m*X) ≤ tr (remainderOp m*X) +
      (lam/2)*(tr (lossOp S*X) + Fee.d*tr (C₁*X)) := by
  refine (bound_left (deduction m) h).trans_eq ?_
  simp only [Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul]

end

/-! Dinur/paper/costscaleprice.tex, costbatch.tex. The two primary
deductions and the opposite-player credit for the current hashed batch (sec:scaleprice). -/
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

/-- Combined scalar price after paying for leakage and subtracting the variance credit. -/
def Bill.total (p j v l : ℝ) :=
  Bill.cost p v l + (lam/2)*(qP*(2*p)+qJ*j-credit*v)

/-- Mean charge evaluated on the propagated residual inputs. -/
def charged :=
  (post v M N n (chargeOp m)+post (reverse v) N M m (chargeOp n))/2

/-- Pay for the mean charge using the actual point and batch losses. -/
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

end

/-! Dinur/paper/costscaleprice.tex. Constants for the integrated
inequality with the actual 14.8 cutoff. All are rational (sec:scaleprice). -/
open Fee Real

namespace Bill

/-- Exponent of the integrated cutoff. -/
def t : ℝ := 74/5
/-- Fraction used to split the penalty term. -/
def z : ℝ := 274/1000
/-- Parameter retained in the integrated estimate. -/
def keep : ℝ := 122/1000
/-- Ratio of the quadratic exponent to the cutoff exponent. -/
def powerRatio := 2/t
/-- Rational lower bound on the integrated gain used here. -/
def gain : ℝ := 38455/100000
/-- Charge multiplier before dividing by the sorted weight. -/
def coeff := β^2*t/(2*(β-1)*(t-1))
/-- Scale of the combined incidence expense. -/
def span := β^2*t^2/(t-1)
/-- Energy coefficient in the integrated inequality. -/
def ce := mult/(2*θ)+(1-z)*lam/4
/-- Variance coefficient in the integrated inequality. -/
def cv := (123/100)*(1-1/t)/β^2
/-- Joint coefficient of the two integrated contributions. -/
def combined := (2*ce+cv)/t
/-- Linear price of twice the directional variance. -/
def linearD : ℝ := 20023/1000
/-- Linear price of the energy. -/
def linearE : ℝ := 1026/10000
/-- Directional deviation coefficient in the incidence correction. -/
def varScale : ℝ := 5841/1000000
/-- Energy coefficient in the incidence correction. -/
def energyScale : ℝ := 7368/1000000

/-- The gain used by the integrated estimate exceeds the final threshold in sec:scaleprice. -/
theorem gain_gt : (38452360 : ℝ)/100000000 < gain := by norm_num [gain]

/-- The chosen gain is positive. -/
lemma gain_pos : 0 < gain := by norm_num [gain]
/-- The charge multiplier is positive. -/
lemma coeff_pos : 0 < coeff := by norm_num [coeff,β,t]
/-- The integrated energy coefficient is positive. -/
lemma ce_pos : 0 < ce := by norm_num [ce,mult,z,lam,θ]
/-- The integrated variance coefficient is positive. -/
lemma cv_pos : 0 < cv := by norm_num [cv,t,β]
/-- The joint scale is positive. -/
lemma span_pos : 0 < span := by norm_num [span,β,t]
/-- The linear energy price is positive. -/
lemma linearE_pos : 0 < linearE := by norm_num [linearE]
/-- Evaluate the variance coefficient exactly. -/
lemma cv_eq : cv = 4715000/16068397 := by norm_num [cv,t,β]
/-- The joint coefficient covers the variance coefficient. -/
lemma joint : cv ≤ combined := by norm_num [combined,ce,mult,z,lam,θ,cv,t,β]
/-- The normalized charge multiplier is nonnegative. -/
lemma bp : 0 ≤ coeff/θ := (div_pos coeff_pos θ_pos).le

/-- Linear trace estimate including the two scalar errors. Arguments are squared mass,
directional variance, pinching energy and trace charge. -/
def Paid (r v e k : ℝ) : Prop :=
  gain*(r-e) ≤ (coeff/θ)*k + linearD*(2*v) + linearE*e

/-! Dinur/paper/costscaleprice.tex, joint cost. Keep the local
energy in the incidence term before completing the square (sec:scaleprice). -/

/-- Linear incidence correction in the two root costs. -/
def wedge (x y : ℝ) := varScale*x + energyScale*y

/-- Combined quadratic expense after the incidence correction. -/
def expense (x y : ℝ) :=
  span*(combined*x^2 + 2*ce*√(2/t)*x*wedge x y + (ce+cv)*(wedge x y)^2)

/-- The incidence correction is nonnegative for nonnegative inputs. -/
lemma wedge_nn {x y : ℝ} (h : 0 ≤ x) (k : 0 ≤ y) : 0 ≤ wedge x y := by
  unfold wedge varScale energyScale
  positivity

/-- Bound the combined expense by the two linear prices on squared costs. -/
lemma linear_cost {x y : ℝ} (h : 0 ≤ x) (k : 0 ≤ y) :
    expense x y ≤ linearD*x^2+linearE*y^2 := by
  have g : √(2/t) ≤ 367608/1000000 := by rw [sqrt_le_iff]; norm_num [t]
  have q := mul_le_mul_of_nonneg_left g
    (mul_nonneg span_pos.le (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ce_pos.le)
      (mul_nonneg h (wedge_nn h k))))
  have s := sq_nonneg ((366/100)*x-y)
  unfold expense
  norm_num [span,combined,ce,cv,mult,z,lam,θ,β,t,wedge,varScale,energyScale,
    linearD,linearE] at q ⊢
  linarith only [q,s,sq_nonneg x,sq_nonneg y]

/-- Deduce the linear trace estimate from the integrated inequality. -/
theorem pay {r v e k : ℝ} (d : 0 ≤ v) (p : 0 ≤ e)
    (bound : gain*(r-e) ≤ (coeff/θ)*k + expense (√(2*v)) (√e)) :
    Paid r v e k := by
  have a := linear_cost (sqrt_nonneg (2*v)) (sqrt_nonneg e)
  rw [sq_sqrt (by positivity),sq_sqrt p] at a
  exact bound.trans (by linarith only [a])

/-! Dinur/paper/costgrove.tex eq:largeractive. A common Young
parameter lets us average the squared alternatives directly. -/

/-- Common rational upper bound on the two feedback coefficients. -/
def slope : ℝ := 1432/10000000
/-- Rational bound on the line comparison multiplier. -/
def limit : ℝ := 72033/100000

/-- The active coefficient fits the common bound. -/
lemma slope_B : cutoffB ≤ slope := by
  rw [cutoffB,← le_sub_iff_add_le',sqrt_le_iff,edge,mul_pow,
    sq_sqrt h_pos.le,ratio,sq_sqrt (by norm_num [W.s₀])]
  norm_num [slope,h,W.s₀]

/-- The line comparison fits the rational multiplier. -/
lemma line_bound : W.lineCut ≤ limit := by
  have a : √(14/262144) ≤ 7308/1000000 := by rw [sqrt_le_iff]; norm_num
  have b : √(W.s₀/(1-W.s₀)) ≤ 8054/1000000 := by rw [sqrt_le_iff]; norm_num [W.s₀]
  have c : (√2)⁻¹ ≤ 707107/1000000 := by
    rw [← sqrt_inv,sqrt_le_iff]; norm_num
  have d := mul_le_mul (add_le_add (le_refl 1) a) c (by positivity) (by positivity)
  rw [W.lineCut,div_eq_mul_inv (1+_),limit]
  linarith only [d,b]

/-- Replace a feedback coefficient by the common upper bound. -/
lemma loosen {x y l t : ℝ} (hl : 0 ≤ l) (hx : 0 ≤ x)
    (ht : t ≤ slope) (a : (1-t)*l ≤ y+t*x) :
    (1-slope)*l ≤ y+slope*x := by
  linarith only [a,mul_le_mul_of_nonneg_right ht hl,mul_le_mul_of_nonneg_right ht hx]

/-- Square the feedback inequality with the fixed quadratic weights. -/
lemma widen {x y l : ℝ} (hl : 0 ≤ l)
    (a : (1-slope)*l ≤ y+slope*x) :
    l^2 ≤ (100256/100000)*y^2+(92/10000000)*x^2 := by
  have s := pow_le_pow_left₀
    (mul_nonneg (show 0 ≤ 1-slope by norm_num [slope]) hl) a 2
  unfold slope at s
  linarith only [s,sq_nonneg ((227/100000)*y-(1432/10000000)*x),sq_nonneg x,sq_nonneg y]

end Bill

end Grove
end MIPStar.GapFormal.ScalePrice
