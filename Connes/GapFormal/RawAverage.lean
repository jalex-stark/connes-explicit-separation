import Connes.GapFormal.HarmonicControl
import Connes.GapFormal.RawPayment

/-! costblock.tex eq:blockprice. Use ε=.046, bounding r only once. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq

section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Real

variable {x y c : ℝ}
variable {I J K Z E M V C T Z₀ B : ℝ}

/-- Convert the within-point bound to a root estimate. -/
lemma root_cap (m : 0 ≤ M) (u : I ≤ 4*M) : √I ≤ 2*√M := by
  rw [sqrt_le_iff,mul_pow,sq_sqrt m]
  exact ⟨by positivity,by linarith only [u]⟩

/-- Absorb the occurrence of point variation on both sides. -/
lemma absorb (m : 0 ≤ M) (i : 0 ≤ I) (v : 0 ≤ V) (u : I ≤ 4*M)
    (l : √V ≤ √(2*(Grove.h*E)) + √(W.s₀*(V+I))) :
    (1-8053/1000000)*(√M+√V) ≤ (1+8053/1000000)*√M + √(2*(Grove.h*E)) := by
  have a : 0 ≤ W.s₀ := by norm_num [W.s₀]
  have b : √W.s₀ ≤ 8053/1000000 := by rw [sqrt_le_iff]; norm_num [W.s₀]
  rw [sqrt_mul a] at l
  have g := mul_le_mul_of_nonneg_right b (sqrt_nonneg (V+I))
  linarith only [l,g,Prompt.root_sum v i,root_cap m u]

/-- Square the absorbed estimate with the fixed energy allowance. -/
lemma absorb_sq (m : 0 ≤ M) (i : 0 ≤ I) (v : 0 ≤ V) (e : 0 ≤ E) (u : I ≤ 4*M)
    (l : √V ≤ √(2*(Grove.h*E)) + √(W.s₀*(V+I))) :
    (√M+√V)^2 ≤ 1080244/1000000*M + 24684/10000000*E := by
  have a := absorb m i v u l
  have b := pow_le_pow_left₀ (by
    exact mul_nonneg (by norm_num) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))) a 2
  have s := sq_nonneg ((46/1000)*(1+8053/1000000)*√M - √(2*(Grove.h*E)))
  have h := sq_sqrt (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (mul_nonneg Grove.h_pos.le e))
  unfold Grove.h at b s h
  linarith only [b,s,h,sq_sqrt m,m,e]

/-! costblock.tex eq:blockprice with costrest.tex and costweighted.tex deductions. -/

/-- Combine the variance, mismatch and movement bounds into one charge. -/
lemma aggregate (m : 0 ≤ M) (i : 0 ≤ I) (j : 0 ≤ J) (v : 0 ≤ V) (e : 0 ≤ E)
    (u : I ≤ 4*M) (w : J ≤ 4*M) (p : I+J ≤ 2417/1000*(2*M) + (1/3)*(2*Z))
    (s : √K ≤ √J+√V) (l : √V ≤ √(2*(Grove.h*E)) + √(W.s₀*(V+I))) (d : C ≤ I+V+K) :
    C ≤ 2*((1417/1000+1080244/1000000)*M + 24684/10000000*E + Z/3) := by
  have a := (sqrt_le_iff.mp s).2
  have b := mul_le_mul_of_nonneg_right (root_cap m w) (sqrt_nonneg V)
  have g := absorb_sq m i v e u l
  linarith only [d,p,a,b,g,sq_sqrt j,sq_sqrt v,sq_sqrt m]

/-- Settle the weighted separate and whole tests against the available prices. -/
lemma settle (m : 0 ≤ M) (e : 0 ≤ E) (z : 0 ≤ Z)
    (c : C ≤ 2*((1417/1000+1080244/1000000)*M + 24684/10000000*E + Z/3))
    (u : 2*T ≤ C) (w : 2*B ≤ C + Z₀) :
    lam*(B+(mult-1)*T) + mult*(1-keep)*E ≤
      c₀*M + lam/2*Z₀ + (mult-θ)*lam/2*(E+Z) := by
  unfold lam mult keep θ c₀
  linarith only [u,w,c,m,e,z]

end Harmonic

/-! costblock.tex eq:blockprice as used in costweighted.tex and costrest.tex. -/
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)
variable (P R : Projectors F ι)
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
open Real Curve

variable (c : Chart F)
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

variable [DecidableEq F] (e₀ : Geometry F) (N : Instruments F ι)
local notation "S₁" => (scan e₀ N)

/-- Whole and separate blocks funded together for every positive insertion (eq:blockprice). -/
theorem price [CharP F 2] (l : e₀.lines = through c) (r : Prompt.Rare c e₀)
    (q : Fintype.card F = 2^18) : BlockPrice S₁ := by
  intro B p
  obtain ⟨V,k⟩ := exists_book p S₁
  obtain ⟨i,j⟩ := separate V p S₁ k
  obtain ⟨u,w⟩ := mean_prices V p S₁ k
  have m := Ramp.var_pos S₁ p
  have en := Ramp.en_pos S₁ p
  have t := aggregate m (Grid.nonneg _ (intra_nn V p S₁)) (Grid.nonneg _ (self_nn' V p S₁))
    (Grid.nonneg _ (variety_nn V p S₁)) en i j (joint V p S₁ k) (move_cap V p S₁)
    (motion V p c e₀ N l r k q) (cost_bound V p S₁)
  simpa only [pow_two] using settle m en (drift_nn S₁ B p) t u w

end Harmonic

end Grove
end

/-! costblock.tex eq:blockprice at the raw line collision and incidence rates. -/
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
open Harmonic Block Real BridgeLift

/-- Upper bound on collision of distinct raw line reports. -/
def err : ℝ := 18/10000
/-- Upper bound on the reciprocal field size in the sampling estimate. -/
def rep : ℝ := 4/1000000

variable {I J K Z E M V C T Z₀ B : ℝ}

/-- Absorb the between-point variation into energy and variance. -/
lemma move_bound (m : 0 ≤ M) (i : 0 ≤ I) (v : 0 ≤ V) (e : 0 ≤ E) (u : I ≤ 4*M)
    (l : √V ≤ √(2*(err*E)) + √(rep*(V+I))) :
    V ≤ 4/1000*E + 2/10000*M := by
  have a := (sqrt_le_iff.mp l).2
  have s := sq_nonneg (√(2*(err*E))/10 - √(rep*(V+I)))
  have b := sq_sqrt (show 0 ≤ 2*(err*E) by unfold err; positivity)
  have c := sq_sqrt (show 0 ≤ rep*(V+I) by unfold rep; positivity)
  unfold err rep at *
  linarith only [a,s,b,c,u,m,e]

/-- Aggregate the raw harmonic charges using the movement estimate. -/
lemma budget_bound (m : 0 ≤ M) (i : 0 ≤ I) (j : 0 ≤ J) (v : 0 ≤ V) (e : 0 ≤ E)
    (u : I ≤ 4*M) (w : J ≤ 4*M) (p : I+J ≤ 2417/1000*(2*M) + (1/3)*(2*Z))
    (s : √K ≤ √J+√V) (l : √V ≤ √(2*(err*E)) + √(rep*(V+I))) (d : C ≤ I+V+K) :
    C ≤ 2*(34/10*M + 1/100*E + Z/3) := by
  have a := (sqrt_le_iff.mp s).2
  have b := sq_nonneg (45/100*√J - √V)
  have g := move_bound m i v e u l
  linarith only [d,p,a,b,g,sq_sqrt j,sq_sqrt v,w,m,e]

/-- Pay for the two tests at the raw weights. -/
lemma settle_budget (m : 0 ≤ M) (e : 0 ≤ E) (z : 0 ≤ Z)
    (c : C ≤ 2*(34/10*M + 1/100*E + Z/3))
    (u : 2*T ≤ C) (w : 2*B ≤ C + Z₀) :
    lam*(3/2*B+(big-3/2)*T) + big*(1-keep)*E ≤
      3/2*(c₀*M + lam/2*Z₀) + (big-θ)*lam/2*(E+Z) := by
  unfold lam big keep θ c₀
  linarith only [u,w,c,m,e,z]

variable [Field F] (S : Scan F ι)

/-- Harmonic incidence estimate on raw readings. -/
def Travel : Prop :=
  ∀ (H : Op ι) (a : 0 ≤ H) (Q : Scheme), Book Q a S →
    √(Q.avg (variety Q a S)) ≤ √(2*(err * energy S H)) +
      √(rep * (Q.avg (variety Q a S) + Q.avg (intra Q a S)))

/-- Obtain the raw block funding condition from harmonic movement. -/
theorem funded (r : Travel S) : Funded S := by
  intro B p
  obtain ⟨V,k⟩ := exists_book p S
  obtain ⟨i,j⟩ := separate V p S k
  obtain ⟨u,w⟩ := mean_prices V p S k
  have m := Ramp.var_pos S p
  have en := Ramp.en_pos S p
  have t := budget_bound m (Ramp.Grid.nonneg _ (intra_nn V p S))
    (Ramp.Grid.nonneg _ (self_nn' V p S))
    (Ramp.Grid.nonneg _ (variety_nn V p S)) en i j (Harmonic.joint V p S k) (move_cap V p S)
    (r B p V k) (cost_bound V p S)
  simpa only [pow_two] using settle_budget m en (drift_nn S B p) t u w

end

/-! costscaleprice.tex. First-game joint cost and integration (sec:scaleprice). -/
section
open Real Ramp BridgeLift Block

variable [Field F] (S : Scan F ι) {X : Op ι} (h : 0 ≤ X)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

/-- Movement allowance for the raw incidence and collision rates. -/
def margin (x y : ℝ) := 3/1000*x+44/1000*y
/-- Quadratic joint expense with the raw movement allowance. -/
def bill (x y : ℝ) :=
  span*(Bill.combined*x^2 + 2*ce*√(2/t)*x*margin x y + (ce+cv)*(margin x y)^2)

/-- The raw movement allowance is nonnegative. -/
lemma margin_nn {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) : 0 ≤ margin x y := by
  unfold margin
  positivity

/-- Pay the raw quadratic expense with the two linear coefficients. -/
lemma linear_price {x y : ℝ} (p : 0 ≤ x) (k : 0 ≤ y) :
    bill x y ≤ 22*x^2+16/10*y^2 := by
  have g : √(2/t) ≤ 367608/1000000 := by rw [sqrt_le_iff]; norm_num [t]
  have q := mul_le_mul_of_nonneg_left g
    (mul_nonneg span_pos.le (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ce_pos.le)
      (mul_nonneg p (margin_nn p k))))
  have s := sq_nonneg ((165/100)*x-y)
  unfold bill
  norm_num [span,Bill.combined,ce,cv,mult,z,lam,θ,β,t,margin] at q ⊢
  linarith only [q,s,sq_nonneg x,sq_nonneg y]

/-- JointPrice cost at the actual eigenvalues. -/
def JointPrice : Prop :=
  ∀ {X : Op ι} (h : 0 ≤ X) (Q : Grid), Fits Q (Ramp.spectra S h) →
    ce*β^2*Q.avg (fun u => energy S (Ramp.total S h u)) + cv*β^2*Q.avg (Ramp.spread S h) ≤
      bill (√(2*tr (C₁ * X^2))) (√(energy S X))
/-- Spectral incidence estimate still needed for the joint bound. -/
def Moves : Prop :=
  ∀ {H : Op ι} (h : 0 ≤ H) (Q : Grid), Fits Q (Ramp.spectra S h) →
    √(Q.normInt (betweenPt S h)) ≤ margin (√(D₀ S H)) (√(energy S H))

/-- Derive the first-game joint price from the motion estimate. -/
theorem from_motion (m : Moves S) : JointPrice S := by
  intro H h Q k
  have b := m h Q k
  have a := (move_energy S h Q).trans (add_le_add (sqrt_le_sqrt (point_energy S h k)) b)
  have r := joint_scalar (A_pos S H) (margin_nn (sqrt_nonneg _) (sqrt_nonneg _)) (A_cap S h)
    a (sqrt_le_iff.mp b).2 (within_end S h k)
  have j := mul_le_mul_of_nonneg_left r span_pos.le
  unfold bill
  change _ ≤ span * (Bill.combined * (√(D₀ S H))^2 + _ + _)
  rw [sq_sqrt (D_pos S h)]
  refine le_trans (le_of_eq ?_) j
  rw [← Grid.norm_add,← show Ramp.spread S h =
    (fun u => withinPt S h u + betweenPt S h u) from funext (split_spread S h)]
  rw [show span = Fee.β^2*Ramp.scale by unfold span Ramp.scale; ring]
  rw [← Q.rescale (Ramp.spread S h),← Q.rescale (fun u => energy S (Ramp.total S h u))]
  ring

/-! Integrate the first-game comparison along the same ramp (sec:scaleprice). -/
open Penalty

/-- Integrate the reduced reward on a common exact rule. -/
theorem averaged {K : Op ι} (s : Raw.Static S K) :
    ∃ Q : Grid, Fits Q (Ramp.spectra S h) ∧
      92/100*Q.avg (fun u => Ramp.score (Ramp.total S h u)) ≤
      Q.avg (fun u => digest S (priceOp S K) (Ramp.total S h u)) := by
  obtain ⟨Z,k⟩ := path_total S h
  let φ := fun u => Ramp.score (Ramp.total S h u) - 100/92*digest S (priceOp S K) (Ramp.total S h u)
  have c : Continuous (fun u => volumeWeight u * φ u) := by
    simp_rw [φ,mul_sub,mul_left_comm (volumeWeight _) (100/92)]
    exact (path_score k).sub (continuous_const.mul (path_digest S k _))
  have e := integrate k φ c fun u a => by
    unfold φ
    linarith only [s _ (k.pos u) (k.le u a.1.le)]
  obtain ⟨Q,m,j⟩ := exact_grid (Ramp.spectra S h) φ (fun i => eig_nonneg _ _) c
  have g := j.le.trans e
  unfold φ at g
  rw [Grid.sub,Grid.mul] at g
  exact ⟨Q,m,by linarith only [g]⟩

/-- Linear trace inequality at first-game rates, keeping the original charge operator. -/
def Paid (r v e k : ℝ) : Prop :=
  92/100*gain*(r-e) ≤ (3/2)*(coeff/θ)*k + 22*(2*v) + 16/10*e

/-- Derive the raw linear trace inequality including the scaled charge. -/
theorem integrated {K : Op ι} (p : 0 ≤ K) (s : Raw.Static S ((3/2:ℝ) • K))
    (j : JointPrice S) (a : 0 ≤ X) :
    Paid (tr (X^2)) (tr (C₁ * X^2)) (energy S X) (tr (K*tau S (X^2))) := by
  obtain ⟨Q,b,d⟩ := averaged S a s
  unfold digest at d
  rw [score_total S a b,Grid.add,Grid.mul,Grid.mul] at d
  have v : 0 ≤ cv*β^2*Q.avg (Ramp.spread S a) := by
    refine mul_nonneg (mul_nonneg cv_pos.le (sq_nonneg _)) (Grid.nonneg _ ?_)
    intro u
    rw [split_spread]
    exact add_nonneg (Block.within_nn S a u) (Block.between_nn S a u)
  have c := Ramp.charge S a b (smul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) p)
  rw [Matrix.smul_mul,tr_smul] at c
  have r := linear_price (sqrt_nonneg (2*tr (C₁*X^2))) (sqrt_nonneg (energy S X))
  rw [sq_sqrt (mul_nonneg (by norm_num) (Ramp.var_pos S a)),sq_sqrt (Ramp.en_pos S a)] at r
  unfold Paid
  linarith only [d,j a Q b,c,v,r]

end

/-! costfirst.tex. Close the first-game feedback loop with J=P and K=21 (sec:intermediate). -/
section
open Real Hash

variable {p v l x r e k : ℝ}

/-- Feedback coefficient in the raw active estimate. -/
def slope : ℝ := 4/1000

/-- Solve the active bound for prediction error at the raw slope. -/
lemma active_cost (hp : 0 ≤ p) (hx : 0 ≤ x) (hl : 0 ≤ l)
    (a : (1-slope)*√l ≤ √(2*p)+slope*√x) :
    l ≤ 232/100*p + 18/100000*x := by
  have q := pow_le_pow_left₀ (mul_nonneg (by norm_num [slope]) (sqrt_nonneg _)) a 2
  have w := sq_nonneg (13/100*√(2*p) - slope*√x)
  rw [mul_pow,sq_sqrt hl,add_sq,mul_pow,sq_sqrt hx,sq_sqrt (by positivity)] at q
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt hx,sq_sqrt (by positivity)] at w
  norm_num [slope] at q w
  linarith only [q,w,hp,hx]

set_option maxHeartbeats 3000000 in
/-- Eliminate the errors to obtain twice the squared factor 21 times point loss. -/
theorem bound (hp : 0 ≤ p) (hv : 0 ≤ v) (hl : 0 ≤ l) (hx : 0 ≤ x)
    (hw : 0 ≤ 2*p-2*v) (cost : Raw.Paid r v e k) (fail : x ≤ r+106/100*l)
    (h : k ≤ Bill.total p p v l)
    (g : e ≤ v+(√(2*p-2*v)+√(6*l))^2)
    (f : (1-slope)*√l ≤ √(2*p)+slope*√x) : x ≤ 2*21^2*p := by
  have a := Bill.two_roots hw (show 0 ≤ 6*l by positivity)
  have b := Bill.two_roots (show 0 ≤ p-v by linarith) (show 0 ≤ 3*l by positivity)
  have c := active_cost hp hx hl f
  unfold Raw.Paid at cost
  norm_num [gain,coeff,β,t,θ] at cost
  norm_num [Bill.total,Bill.cost,a₁,b₁,q₁,c₀,G₀,w,α,ν,z₀,H₀,F₀,f₀,κ₀,θ,
    qP,qJ,credit,Fee.c,Fee.r,Fee.s,Fee.g,Fee.m,Fee.scale,Fee.d,β,lam,numerator,
    Scan.denominator,Prism.factor,chi] at h
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at b
  have q : x ≤ 501*p+76*v+109*l := by
    linarith only [hp,hv,hl,hw,cost,fail,h,g,a,b]
  linarith only [q,c,hp,hw]

end

/-! Average the two square-root inputs and use the single test for P and J (sec:intermediate). -/

section
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
local notation "P₁" => (Ramp.priceOp S (chargeOp m))
local notation "K₁" => ((3/2 : ℝ) • chargeOp m)
local notation "P₂" => (Ramp.priceOp S K₁)

/-- The integrated bound, linear in the four traces. The argument X is the positive square root,
with no mass normalization required. -/
def Receipt : Prop :=
  ∀ X : Op ι, 0 ≤ X → Paid (tr (X*X)) (tr (C₁*(X*X))) (energy S X)
    (tr (chargeOp m*tau S (X*X)))

/-- Average the raw trace inequalities of both players. -/
lemma mean_charge {a b c d e f g h : ℝ} (p : Paid a b c d) (q : Paid e f g h) :
    Paid ((a+e)/2) ((b+f)/2) ((c+g)/2) ((d+h)/2) := by
  unfold Paid at *
  linarith only [p,q]

/-- Obtain the local trace comparison for a raw player. -/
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

/-- Average the two comparisons at the residual square roots. -/
theorem receipts (p : Receipt m) (q : Receipt n) :
    Paid (res₂ v m n) (vW v M N m n) (energy₂ v M N m n) (charged v M N m n) := by
  have a := mean_charge (p _ (base_pos v n)) (q _ (base_pos (reverse v) m))
  rw [base_sq,base_sq,residual_average,input_average] at a
  exact a

/-- Charge both tests to the single point disagreement. -/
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

/-- Bound mean physical failure in the first game by the squared factor 21. -/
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

end Raw
end Grove

end MIPStar.GapFormal.ScalePrice
